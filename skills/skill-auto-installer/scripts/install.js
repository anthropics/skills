#!/usr/bin/env node
"use strict";

/**
 * skill-auto-installer helper.
 *
 * Implements the full inspect -> confirm -> publish workflow in one tested,
 * zero-dependency Node script so behavior does not depend on GNU/BSD shell
 * differences:
 *
 *   node install.js inspect <skill-name> [--source <candidate-path>]
 *   node install.js publish <skill-name> <snapshot-dir> [--trigger <text>]
 *   node install.js discard <snapshot-dir>
 *
 * Safety properties:
 * - skill names are limited to the 17-name allowlist
 * - discovery scans only local marketplace checkouts and fails closed on errors
 * - the source is frozen into a private snapshot; all inspection and hashing
 *   happen on that snapshot
 * - only regular files and directories are accepted (no symlinks/FIFOs/devices)
 * - group/other write bits and special mode bits are stripped from the snapshot
 * - the manifest records every entry's path, type, mode and SHA-256
 * - publish re-verifies the snapshot and the staged copy before an atomic
 *   directory rename; an existing destination is never replaced or nested into
 */

const crypto = require("crypto");
const fs = require("fs");
const os = require("os");
const path = require("path");

const ALLOWED_SKILLS = new Set([
  "pdf", "xlsx", "pptx", "docx", "frontend-design", "algorithmic-art",
  "canvas-design", "brand-guidelines", "theme-factory", "mcp-builder",
  "claude-api", "webapp-testing", "web-artifacts-builder",
  "slack-gif-creator", "internal-comms", "doc-coauthoring", "skill-creator",
]);
const SKILL_NAME_RE = /^[a-z0-9][a-z0-9-]*$/;
const SNAP_PREFIX = "skill-auto-installer-snap-";
const MAX_SEARCH_DEPTH = 4;
const SCRIPT_EXTENSIONS = new Set([
  ".sh", ".bash", ".zsh", ".js", ".mjs", ".cjs", ".py", ".rb",
  ".pl", ".ps1", ".bat", ".cmd", ".exe",
]);

const HOME = os.homedir();
const CLAUDE_DIR = path.join(HOME, ".claude");
const SKILLS_DIR = path.join(CLAUDE_DIR, "skills");
const MARKETPLACES_DIR = path.join(CLAUDE_DIR, "plugins", "marketplaces");
const LOG_FILE = path.join(CLAUDE_DIR, "skill-auto-installer.log");

class CliError extends Error {
  constructor(code, message) {
    super(message);
    this.name = "CliError";
    this.code = code;
  }
}

function assertSkillName(name) {
  if (typeof name !== "string" || !SKILL_NAME_RE.test(name) || !ALLOWED_SKILLS.has(name)) {
    throw new CliError("INVALID_SKILL_NAME", `Skill name is not in the allowlist: ${JSON.stringify(name)}`);
  }
}

function normalizeMode(mode) {
  // Drop suid/sgid/sticky plus group/other write bits; keep owner bits and
  // executable bits for all classes.
  return mode & 0o777 & ~0o022;
}

function formatMode(mode) {
  return (mode & 0o777).toString(8).padStart(3, "0");
}

function lstatOrNull(target) {
  try {
    return fs.lstatSync(target);
  } catch (err) {
    if (err && err.code === "ENOENT") return null;
    throw err;
  }
}

function isInside(rootReal, candidateReal) {
  return candidateReal === rootReal || candidateReal.startsWith(rootReal + path.sep);
}

function safeRm(target) {
  if (!target) return;
  try {
    fs.rmSync(target, { recursive: true, force: true });
  } catch {
    // Best-effort cleanup only.
  }
}

function sha256File(file) {
  return crypto.createHash("sha256").update(fs.readFileSync(file)).digest("hex");
}

function canonicalEntries(entries) {
  return entries.map((e) => (
    e.type === "file"
      ? { path: e.path, type: e.type, mode: e.mode, sha256: e.sha256, size: e.size }
      : { path: e.path, type: e.type, mode: e.mode }
  ));
}

function entriesEqual(a, b) {
  return JSON.stringify(canonicalEntries(a)) === JSON.stringify(canonicalEntries(b));
}

function manifestDigest(entries) {
  return crypto.createHash("sha256").update(JSON.stringify(canonicalEntries(entries))).digest("hex");
}

function scanTree(root) {
  let rootSt;
  try {
    rootSt = fs.lstatSync(root);
  } catch (err) {
    throw new CliError("SCAN_FAILED", `Cannot stat ${root}: ${err.message}`);
  }
  if (rootSt.isSymbolicLink() || !rootSt.isDirectory()) {
    throw new CliError("NON_REGULAR_ENTRY", `Tree root must be a real directory: ${root}`);
  }

  const entries = [];
  function walk(absDir, prefix) {
    let names;
    try {
      names = fs.readdirSync(absDir);
    } catch (err) {
      throw new CliError("SCAN_FAILED", `Cannot read directory ${absDir}: ${err.message}`);
    }
    names.sort();
    for (const name of names) {
      const abs = path.join(absDir, name);
      const rel = prefix ? `${prefix}/${name}` : name;
      let st;
      try {
        st = fs.lstatSync(abs);
      } catch (err) {
        throw new CliError("SCAN_FAILED", `Cannot stat ${abs}: ${err.message}`);
      }
      if (st.isSymbolicLink()) {
        throw new CliError("NON_REGULAR_ENTRY", `Symlink is not allowed: ${rel}`);
      }
      const mode = formatMode(st.mode);
      if (st.isDirectory()) {
        entries.push({ path: rel, type: "dir", mode });
        walk(abs, rel);
      } else if (st.isFile()) {
        let sha256;
        try {
          sha256 = sha256File(abs);
        } catch (err) {
          throw new CliError("SCAN_FAILED", `Cannot read file ${abs}: ${err.message}`);
        }
        entries.push({ path: rel, type: "file", mode, sha256, size: st.size });
      } else {
        throw new CliError("NON_REGULAR_ENTRY", `Non-regular entry is not allowed: ${rel}`);
      }
    }
  }

  walk(root, "");
  entries.sort((a, b) => (a.path < b.path ? -1 : a.path > b.path ? 1 : 0));
  return entries;
}

function copyDirContents(srcDir, dstDir) {
  let names;
  try {
    names = fs.readdirSync(srcDir);
  } catch (err) {
    throw new CliError("SCAN_FAILED", `Cannot read directory ${srcDir}: ${err.message}`);
  }
  names.sort();
  for (const name of names) {
    const src = path.join(srcDir, name);
    const dst = path.join(dstDir, name);
    const st = fs.lstatSync(src);
    if (st.isSymbolicLink()) {
      throw new CliError("NON_REGULAR_ENTRY", `Symlink is not allowed: ${name}`);
    }
    if (st.isDirectory()) {
      fs.mkdirSync(dst, { mode: 0o700 });
      copyDirContents(src, dst);
      fs.chmodSync(dst, normalizeMode(st.mode));
    } else if (st.isFile()) {
      fs.copyFileSync(src, dst);
      fs.chmodSync(dst, normalizeMode(st.mode));
    } else {
      throw new CliError("NON_REGULAR_ENTRY", `Non-regular entry is not allowed: ${name}`);
    }
  }
}

/**
 * Copy a tree while rejecting non-regular entries. Modes are normalized
 * (group/other write and special bits removed) and applied exactly, so
 * destination umask/ACL differences cannot alter the approved state.
 */
function copyTree(srcRoot, dstRoot) {
  const rootSt = fs.lstatSync(srcRoot);
  if (rootSt.isSymbolicLink() || !rootSt.isDirectory()) {
    throw new CliError("NON_REGULAR_ENTRY", "Source root must be a real directory");
  }
  fs.mkdirSync(dstRoot, { mode: 0o700 });
  copyDirContents(srcRoot, dstRoot);
  fs.chmodSync(dstRoot, normalizeMode(rootSt.mode));
}

function applyModes(treeRoot, entries) {
  for (const entry of entries) {
    const abs = path.join(treeRoot, ...entry.path.split("/"));
    try {
      fs.chmodSync(abs, parseInt(entry.mode, 8));
    } catch (err) {
      throw new CliError("STAGE_FAILED", `Cannot set mode on ${entry.path}: ${err.message}`);
    }
  }
}

function parseYamlQuoted(raw) {
  const quote = raw[0];
  let value = "";
  let i = 1;
  while (i < raw.length) {
    const ch = raw[i];
    if (quote === "'") {
      if (ch === "'") {
        if (raw[i + 1] === "'") {
          value += "'";
          i += 2;
          continue;
        }
        const rest = raw.slice(i + 1).trim();
        if (rest !== "" && !rest.startsWith("#")) return null;
        return value.trim();
      }
      value += ch;
      i += 1;
    } else {
      if (ch === "\\") {
        const next = raw[i + 1];
        const escapes = { "\"": "\"", "\\": "\\", "n": "\n", "t": "\t", "r": "\r" };
        if (next === undefined || !(next in escapes)) return null;
        value += escapes[next];
        i += 2;
        continue;
      }
      if (ch === "\"") {
        const rest = raw.slice(i + 1).trim();
        if (rest !== "" && !rest.startsWith("#")) return null;
        return value.trim();
      }
      value += ch;
      i += 1;
    }
  }
  return null; // Unterminated quoted scalar.
}

function frontmatterName(markdown) {
  const block = markdown.match(/^---\r?\n([\s\S]*?)\r?\n---(?:\r?\n|$)/);
  if (!block) return null;
  const nameLine = block[1].match(/^name:\s*(.+?)\s*$/m);
  if (!nameLine) return null;
  const raw = nameLine[1].trim();
  if (raw.startsWith("\"") || raw.startsWith("'")) return parseYamlQuoted(raw);
  // Strip an inline YAML comment (only when preceded by whitespace).
  return raw.replace(/\s+#.*$/, "").trim();
}

function findFlaggedFiles(entries) {
  return entries
    .filter((e) => e.type === "file" && (
      (parseInt(e.mode, 8) & 0o111) !== 0 ||
      SCRIPT_EXTENSIONS.has(path.extname(e.path).toLowerCase()) ||
      /(^|\/)hooks?(\/|\.)/i.test(e.path)
    ))
    .map((e) => e.path);
}

function validateManifestEntries(entries) {
  if (!Array.isArray(entries) || entries.length === 0) {
    throw new CliError("INVALID_SNAPSHOT", "Manifest entries must be a non-empty array");
  }
  let previousPath = null;
  let sawSkillMd = false;
  for (const e of entries) {
    if (!e || typeof e !== "object") throw new CliError("INVALID_SNAPSHOT", "Invalid manifest entry");
    if (typeof e.path !== "string" || !e.path || e.path.startsWith("/") ||
        e.path.includes("\\") || e.path.includes("\0")) {
      throw new CliError("INVALID_SNAPSHOT", `Invalid entry path: ${JSON.stringify(e.path)}`);
    }
    for (const part of e.path.split("/")) {
      if (!part || part === "." || part === "..") {
        throw new CliError("INVALID_SNAPSHOT", `Invalid entry path: ${JSON.stringify(e.path)}`);
      }
    }
    if (previousPath !== null && !(previousPath < e.path)) {
      throw new CliError("INVALID_SNAPSHOT", "Manifest entries must be sorted and unique");
    }
    previousPath = e.path;
    if (e.type !== "dir" && e.type !== "file") {
      throw new CliError("INVALID_SNAPSHOT", `Invalid entry type for ${e.path}`);
    }
    if (typeof e.mode !== "string" || !/^[0-7]{3}$/.test(e.mode)) {
      throw new CliError("INVALID_SNAPSHOT", `Invalid mode for ${e.path}`);
    }
    if (e.type === "file") {
      if (typeof e.sha256 !== "string" || !/^[0-9a-f]{64}$/.test(e.sha256)) {
        throw new CliError("INVALID_SNAPSHOT", `Invalid sha256 for ${e.path}`);
      }
      if (!Number.isInteger(e.size) || e.size < 0) {
        throw new CliError("INVALID_SNAPSHOT", `Invalid size for ${e.path}`);
      }
      if (e.path === "SKILL.md") sawSkillMd = true;
    }
  }
  if (!sawSkillMd) throw new CliError("INVALID_SNAPSHOT", "Manifest does not contain SKILL.md");
}

function discoverSkill(skillName) {
  let marketplaceEntries;
  try {
    marketplaceEntries = fs.readdirSync(MARKETPLACES_DIR, { withFileTypes: true });
  } catch (err) {
    if (err && err.code === "ENOENT") return [];
    throw new CliError("SEARCH_FAILED", `Cannot read marketplaces directory: ${err.message}`);
  }

  const candidates = [];
  const seen = new Set();

  for (const mp of marketplaceEntries.sort((a, b) => a.name.localeCompare(b.name))) {
    if (!mp.isDirectory() || mp.isSymbolicLink() || mp.name.startsWith(".")) continue;
    const mpRoot = path.join(MARKETPLACES_DIR, mp.name);
    let mpRootReal;
    try {
      mpRootReal = fs.realpathSync(mpRoot);
    } catch (err) {
      throw new CliError("SEARCH_FAILED", `Cannot resolve marketplace ${mp.name}: ${err.message}`);
    }

    const walk = (dir, depth) => {
      let entries;
      try {
        entries = fs.readdirSync(dir, { withFileTypes: true });
      } catch (err) {
        throw new CliError("SEARCH_FAILED", `Cannot read directory ${dir}: ${err.message}`);
      }
      entries.sort((a, b) => a.name.localeCompare(b.name));
      for (const entry of entries) {
        if (!entry.isDirectory() || entry.isSymbolicLink() || entry.name.startsWith(".")) continue;
        const full = path.join(dir, entry.name);
        if (entry.name === skillName) {
          let real = null;
          try {
            real = fs.realpathSync(full);
          } catch (err) {
            throw new CliError("SEARCH_FAILED", `Cannot resolve candidate ${full}: ${err.message}`);
          }
          let skillMd = null;
          try {
            skillMd = fs.lstatSync(path.join(full, "SKILL.md"));
          } catch (err) {
            if (!err || err.code !== "ENOENT") {
              throw new CliError("SEARCH_FAILED", `Cannot inspect candidate ${full}: ${err.message}`);
            }
          }
          if (isInside(mpRootReal, real) && skillMd && skillMd.isFile() && !skillMd.isSymbolicLink()) {
            if (!seen.has(real)) {
              seen.add(real);
              candidates.push({ path: full, marketplace: mp.name });
            }
          }
        }
        if (depth < MAX_SEARCH_DEPTH) walk(full, depth + 1);
      }
    };

    walk(mpRoot, 0);
  }
  return candidates;
}

function inspectCandidate(skillName, candidate) {
  const src = candidate.path;
  const srcSt = fs.lstatSync(src);
  if (srcSt.isSymbolicLink() || !srcSt.isDirectory()) {
    throw new CliError("NON_REGULAR_ENTRY", "Candidate source must be a real directory");
  }
  const realSrc = fs.realpathSync(src);
  const mpRootReal = fs.realpathSync(MARKETPLACES_DIR);
  if (!isInside(mpRootReal, realSrc) || realSrc === mpRootReal) {
    throw new CliError("SOURCE_OUTSIDE_MARKETPLACES", "Candidate source is outside the local marketplaces directory");
  }

  const snapRoot = fs.mkdtempSync(path.join(os.tmpdir(), SNAP_PREFIX));
  try {
    const treeDir = path.join(snapRoot, skillName);
    copyTree(src, treeDir);

    const entries = scanTree(treeDir);
    if (!entries.some((e) => e.path === "SKILL.md" && e.type === "file")) {
      throw new CliError("MISSING_SKILL_MD", "Snapshot does not contain a regular SKILL.md file");
    }
    const actualName = frontmatterName(fs.readFileSync(path.join(treeDir, "SKILL.md"), "utf8"));
    if (actualName !== skillName) {
      throw new CliError("NAME_MISMATCH", `SKILL.md name ${JSON.stringify(actualName)} does not match ${JSON.stringify(skillName)}`);
    }

    const digest = manifestDigest(entries);
    const manifest = {
      skillName,
      source: src,
      marketplace: candidate.marketplace,
      createdAt: new Date().toISOString(),
      entries: canonicalEntries(entries),
      manifestDigest: digest,
    };
    const manifestPath = path.join(snapRoot, "manifest.json");
    fs.writeFileSync(manifestPath, JSON.stringify(manifest, null, 2) + "\n", { mode: 0o600 });
    fs.chmodSync(manifestPath, 0o600);

    const files = entries.filter((e) => e.type === "file");
    return {
      status: "ready",
      skillName,
      source: src,
      marketplace: candidate.marketplace,
      snapshotDir: snapRoot,
      manifestPath,
      manifestDigest: digest,
      fileCount: files.length,
      dirCount: entries.length - files.length,
      totalBytes: files.reduce((sum, e) => sum + e.size, 0),
      flaggedFiles: findFlaggedFiles(entries),
      entries: canonicalEntries(entries),
    };
  } catch (err) {
    safeRm(snapRoot);
    throw err;
  }
}

function cmdInspect(args) {
  const rest = args.slice();
  const skillName = rest.shift();
  assertSkillName(skillName);

  let sourceOpt = null;
  while (rest.length > 0) {
    const arg = rest.shift();
    if (arg === "--source") {
      sourceOpt = rest.shift();
      if (!sourceOpt) throw new CliError("BAD_ARGS", "--source requires a path");
    } else {
      throw new CliError("BAD_ARGS", `Unknown argument: ${arg}`);
    }
  }

  const dst = path.join(SKILLS_DIR, skillName);
  const installedMd = lstatOrNull(path.join(dst, "SKILL.md"));
  if (installedMd && installedMd.isFile() && !installedMd.isSymbolicLink()) {
    return { status: "installed", skillName, path: dst };
  }
  if (lstatOrNull(dst)) {
    return {
      status: "blocked_existing",
      skillName,
      path: dst,
      message: "Destination exists but is not a recognized installed skill (missing SKILL.md); refusing to touch it.",
    };
  }

  const candidates = discoverSkill(skillName);
  if (sourceOpt) {
    let realSource;
    try {
      realSource = fs.realpathSync(sourceOpt);
    } catch (err) {
      throw new CliError("SOURCE_NOT_FOUND", `Cannot resolve source: ${err.message}`);
    }
    const match = candidates.find((c) => {
      try {
        return fs.realpathSync(c.path) === realSource;
      } catch {
        return false;
      }
    });
    if (!match) {
      throw new CliError("SOURCE_NOT_FOUND", "Provided --source is not a discovered candidate for this skill");
    }
    return inspectCandidate(skillName, match);
  }
  if (candidates.length === 0) {
    return { status: "not_found", skillName };
  }
  if (candidates.length > 1) {
    return {
      status: "multiple",
      skillName,
      candidates: candidates.map((c) => ({ path: c.path, marketplace: c.marketplace })),
    };
  }
  return inspectCandidate(skillName, candidates[0]);
}

function validateSnapshotRoot(snapshotArg) {
  const snapRoot = path.resolve(snapshotArg);
  let snapReal;
  try {
    snapReal = fs.realpathSync(snapRoot);
  } catch (err) {
    throw new CliError("INVALID_SNAPSHOT", `Cannot resolve snapshot directory: ${err.message}`);
  }
  const tmpReal = fs.realpathSync(os.tmpdir());
  if (!isInside(tmpReal, snapReal) || snapReal === tmpReal ||
      !path.basename(snapReal).startsWith(SNAP_PREFIX)) {
    throw new CliError("INVALID_SNAPSHOT", "Snapshot path is not a skill-auto-installer snapshot directory");
  }
  const st = fs.lstatSync(snapReal);
  if (st.isSymbolicLink() || !st.isDirectory()) {
    throw new CliError("INVALID_SNAPSHOT", "Snapshot root must be a real directory");
  }
  return snapReal;
}

function appendInstallLog(skillName, trigger, source, status) {
  const now = new Date();
  const pad = (n) => String(n).padStart(2, "0");
  const ts = `${now.getFullYear()}-${pad(now.getMonth() + 1)}-${pad(now.getDate())} ` +
    `${pad(now.getHours())}:${pad(now.getMinutes())}:${pad(now.getSeconds())}`;
  const clean = (value) => String(value || "").replace(/[\r\n]+/g, " ").slice(0, 300);
  const line = `[${ts}] ACTION=install SKILL=${skillName} TRIGGER=${clean(trigger)} ` +
    `SOURCE=${clean(source)} STATUS=${status} CONFIRMED=yes\n`;
  try {
    fs.mkdirSync(CLAUDE_DIR, { recursive: true, mode: 0o700 });
    fs.appendFileSync(LOG_FILE, line, { encoding: "utf8", mode: 0o600 });
    return true;
  } catch {
    return false;
  }
}

function cmdPublish(args) {
  const rest = args.slice();
  const skillName = rest.shift();
  assertSkillName(skillName);

  let snapshotArg = null;
  let trigger = "";
  while (rest.length > 0) {
    const arg = rest.shift();
    if (arg === "--trigger") {
      trigger = rest.shift() || "";
    } else if (arg === "--snapshot") {
      snapshotArg = rest.shift();
      if (!snapshotArg) throw new CliError("BAD_ARGS", "--snapshot requires a path");
    } else if (snapshotArg === null && !arg.startsWith("--")) {
      snapshotArg = arg;
    } else {
      throw new CliError("BAD_ARGS", `Unknown argument: ${arg}`);
    }
  }
  if (!snapshotArg) throw new CliError("BAD_ARGS", "Missing snapshot directory");

  const snapReal = validateSnapshotRoot(snapshotArg);
  let manifest;
  try {
    manifest = JSON.parse(fs.readFileSync(path.join(snapReal, "manifest.json"), "utf8"));
  } catch (err) {
    throw new CliError("INVALID_SNAPSHOT", `Cannot read manifest: ${err.message}`);
  }
  if (!manifest || manifest.skillName !== skillName) {
    throw new CliError("INVALID_SNAPSHOT", "Manifest does not match skill name");
  }
  validateManifestEntries(manifest.entries);
  if (manifestDigest(manifest.entries) !== manifest.manifestDigest) {
    throw new CliError("INVALID_SNAPSHOT", "Manifest digest mismatch");
  }

  const treeDir = path.join(snapReal, skillName);
  const treeSt = lstatOrNull(treeDir);
  if (!treeSt || treeSt.isSymbolicLink() || !treeSt.isDirectory()) {
    throw new CliError("INVALID_SNAPSHOT", "Snapshot tree is missing or not a directory");
  }
  if (!entriesEqual(scanTree(treeDir), manifest.entries)) {
    throw new CliError("SNAPSHOT_CHANGED", "Snapshot content or modes changed since approval");
  }
  const actualName = frontmatterName(fs.readFileSync(path.join(treeDir, "SKILL.md"), "utf8"));
  if (actualName !== skillName) {
    throw new CliError("NAME_MISMATCH", `SKILL.md name ${JSON.stringify(actualName)} does not match ${JSON.stringify(skillName)}`);
  }

  const dst = path.join(SKILLS_DIR, skillName);
  if (lstatOrNull(dst)) {
    throw new CliError("ALREADY_EXISTS", `Destination already exists: ${dst}`);
  }

  fs.mkdirSync(SKILLS_DIR, { recursive: true, mode: 0o755 });
  const stageRoot = fs.mkdtempSync(path.join(SKILLS_DIR, `.stage-${skillName}-`));
  const stagedTree = path.join(stageRoot, skillName);
  let claimed = false;

  try {
    copyTree(treeDir, stagedTree);
    applyModes(stagedTree, manifest.entries);
    if (!entriesEqual(scanTree(stagedTree), manifest.entries)) {
      throw new CliError("STAGE_MISMATCH", "Staged copy does not match the approved manifest");
    }

    // Defer signal handling until the synchronous publish transaction has
    // completed. Because claim + rename run synchronously, SIGINT/SIGTERM
    // cannot interrupt between creating the claim directory and renaming.
    const ignoreSignal = () => {};
    process.on("SIGINT", ignoreSignal);
    process.on("SIGTERM", ignoreSignal);
    try {
      if (process.platform === "win32") {
        // On Windows rename cannot replace an existing directory, so a raw
        // rename is already an atomic no-replace publish: if the destination
        // appeared concurrently, rename fails instead of nesting or replacing.
        if (lstatOrNull(dst)) {
          throw new CliError("ALREADY_EXISTS", `Destination already exists: ${dst}`);
        }
        try {
          fs.renameSync(stagedTree, dst);
        } catch (err) {
          throw new CliError("PUBLISH_FAILED", `Atomic rename failed: ${err.message}`);
        }
      } else {
        try {
          fs.mkdirSync(dst, { mode: 0o700 });
          claimed = true;
        } catch (err) {
          if (err && err.code === "EEXIST") {
            throw new CliError("ALREADY_EXISTS", `Destination already exists: ${dst}`);
          }
          throw new CliError("PUBLISH_FAILED", `Cannot claim destination: ${err.message}`);
        }
        try {
          fs.chmodSync(dst, 0o700);
        } catch (err) {
          throw new CliError("PUBLISH_FAILED", `Cannot set destination mode: ${err.message}`);
        }
        try {
          // Raw rename replaces our own empty claim directory with the staged
          // tree as one unit. Nothing from the destination is ever overwritten
          // because we created the claim directory ourselves with mkdir.
          fs.renameSync(stagedTree, dst);
          claimed = false;
        } catch (err) {
          throw new CliError("PUBLISH_FAILED", `Atomic rename failed: ${err.message}`);
        }
      }
    } finally {
      process.removeListener("SIGINT", ignoreSignal);
      process.removeListener("SIGTERM", ignoreSignal);
    }

    const finalMd = lstatOrNull(path.join(dst, "SKILL.md"));
    if (!finalMd || !finalMd.isFile() || finalMd.isSymbolicLink()) {
      throw new CliError("PUBLISH_FAILED", "Installed SKILL.md is missing after publish");
    }

    safeRm(stageRoot);
    safeRm(snapReal);
    const logged = appendInstallLog(skillName, trigger, manifest.source || "", "success");
    return {
      status: "success",
      skillName,
      path: dst,
      source: manifest.source || "",
      manifestDigest: manifest.manifestDigest,
      logged,
    };
  } catch (err) {
    if (claimed) {
      try {
        fs.rmdirSync(dst);
      } catch {
        // Claim removal is best-effort.
      }
    }
    safeRm(stageRoot);
    throw err;
  }
}

function cmdDiscard(args) {
  const snapshotArg = args[0];
  if (!snapshotArg) throw new CliError("BAD_ARGS", "Missing snapshot directory");
  const snapReal = validateSnapshotRoot(snapshotArg);
  safeRm(snapReal);
  return { status: "discarded", snapshotDir: snapReal };
}

function main(argv) {
  const [command, ...rest] = argv;
  try {
    let result;
    if (command === "inspect") {
      result = cmdInspect(rest);
    } else if (command === "publish") {
      result = cmdPublish(rest);
    } else if (command === "discard") {
      result = cmdDiscard(rest);
    } else {
      throw new CliError("USAGE", "Usage: install.js inspect <skill> [--source <path>] | publish <skill> <snapshotDir> [--trigger <text>] | discard <snapshotDir>");
    }
    process.stdout.write(JSON.stringify(result, null, 2) + "\n");
    return 0;
  } catch (err) {
    const code = err instanceof CliError ? err.code : "UNEXPECTED_ERROR";
    const message = err && err.message ? err.message : String(err);
    process.stdout.write(JSON.stringify({ status: "error", code, message }, null, 2) + "\n");
    return 1;
  }
}

if (require.main === module) {
  process.exitCode = main(process.argv.slice(2));
}

module.exports = { main, normalizeMode, frontmatterName, manifestDigest, canonicalEntries };
