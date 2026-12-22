#!/usr/bin/env python3
"""profile_check.py - the live check and the report for shared/user-profiles.md.

Needs only Python 3.8+. Copy it unchanged to user-profiles-check/ in the project, beside plan.json
and the driver code, and run it from the project root, where the application runs (inside its
development container, if it has one).

    profile_check.py run [--install] -- COMMAND   run a test, linter or script, logging its hosts
                                              (--install: package installs only; they reach the network)
    profile_check.py calls [FOLDER]           list Claude calls in the code that the plan doesn't cover
    profile_check.py check [--before]         run the plan's checks and save their results
    profile_check.py dry [--no-profile] [ROW ...]   run rows against stand-in replies; no API request
    profile_check.py send --to ... --at-most ...    once per dry run, as the dry run printed it
    profile_check.py report [--unchecked]     write user-profiles-report.html, print the last message

plan.json (each key is required; a command is one shell line, run from the project root; a place
is "file:line"):

    setting, needs      the setting that turns tagging on, and ["NAME"] of others to set before it
                        (not the list of cloud platforms, which is set after linking)
    key                 the environment variable that holds the API key, or "". Commands get a
                        placeholder and send puts this shell's value in; where the shell has none, send
                        leaves it unset for the application's loader. With a saved sign-in (ant auth login), name ANTHROPIC_API_KEY
    setup, teardown     commands run before and after the rows, or null
    profile             command that calls the project's own create-profile function once, for a
                        customer with no stored ID (a new one each run), or null
    unknown             command that makes one call on the platform's key with no customer set and
                        shows the application's log line, which has the word untagged; or null
    hosts               ["host:port"] of Claude calls, as the application's settings loader prints them
    allow               ["host:port"] of throwaway services on this machine or a private network
    ignore              ["host:port"] that are blocked without failing a row (analytics)
    scratch             untracked files and folders the commands write, where git doesn't ignore them
    stubs               places where the driver stubs another service or overrides a setting or parameter
    wrappers            names of functions on the way to Claude that calls can't follow by itself: a
                        method several classes define, or a sender to the project's own API or gateway
    skips               places the calls command lists that aren't entry points: [{"at": folder, file or place,
                        "reason": a row reason, not a Claude call, unused, or not checked (too many to read)}]
    own_keys            true if a customer can bring its own key
    offers_zdr, required   the user's answers (true; false if not picked; null if not sure): they offer customers zero data
                        retention; profiles are required for them, in the cases the docs list
    users_prompt        optional: true if the user said their end users can direct or prompt the model
    zdr_page            URL of the docs page on offering customers zero data retention, if a page you read links one, or "" for the eligibility page.
                        Give the page on applying to Anthropic only if the user said that their customers do
    unread_docs         names of the docs pages that couldn't be fetched or lacked the section needed
    shipped             {"migrate", "backfill dry run", "backfill", "erasure": the command that ships, or null}
    checks              {"tests", "lint", "types", "backfill dry run", "erasure": command or null}. The last
                        two are the shipped command, after only cd, variables, a launcher or a driver
                        file, and run after setup, on a throwaway database
    flags               what the user must look at: [{"at": place, "kind": bug | decision |
                        release needed (production installs a published copy of this code) | rollout step |
                        unplanned change (anything that differs from the approved plan) | left behind,
                        "what": the problem in 8 words}]. The report gives the rollout order
    rows                one per entry point (route, job, command, tool) and mode (one customer, several):
      entry, calls      its name, and ["file:line"] of each call in it that leads to Claude
      status            tagged | untagged (a customer's call with no ID) | dont-touch | no-path; all but
                        tagged need a reason: own use, other provider, customer's key, cloud platform,
                        hosted gateway, managed agents, several customers, or customer unknown
      run               command that drives it, or null. With run: starts_at ("entry": through
                        routing, sign-in and access checks, as in production; otherwise "helper"),
                        stand_ins (places of each fake or hand-built object between the entry and
                        Claude, or of an ID check before Claude; not throwaway stores or made-up
                        data), production_differs (["litellm 1.2.0 1.3.0"]: package, version run,
                        production's version, on that same span), customers (2 if one run can cover several, else 1). A
                        helper, stand-in or difference keeps the row from counting as checked.
                        Optional: fallback (true: the first kind of request gets a 529, or a 429 on Converse), replies
                        (in turn: text, or {"tool": name, "input": {...}}), skip (cases)

Each command gets these PROFILE_CHECK_ variables. URL: after the application resolves a Claude URL,
the driver changes it to URL + "/" + url.replace("://", "/"). ID_A, ID_B: the IDs to store for
made-up customers A and B. WORD_A, WORD_B: a word to put in each customer's content. CLOUD_KEY: a made-up
credential, to use as both the AWS key ID and secret, or as the Google or Azure token or key. CASE: normal
(customer A, or A and B), spoof-header and spoof-body (a customer with no ID whose caller sends
SPOOF as the anthropic-user-profile-id header, or as user_profile_id in the body, batch items and Converse's additionalModelRequestFields), suspended (only a
suspended or excluded customer with no ID), own-key (customer A, with its ID, has saved OWN_KEY as its own
key through each way the application offers), refused (two customers, A's requests get a 400; exit 0
only if B's results were saved), script (the last two checks), unknown, profile, setup or teardown.

The application always gets a stand-in reply. On send, the script repeats the first request of each
kind (host, path, model, stream, tools, output format) twice, changing only the ID. Requests to cloud
platforms are read in the dry run only. The proxy variables point at the script, so a client that
honors them can't reach any other host.
"""
import sys

if not (sys.flags.isolated or getattr(sys.flags, "safe_path", False)):
    del sys.path[0]  # a driver file beside this script must not replace a standard module
import base64, collections, functools, hashlib, hmac, html, http.client, ipaddress, json, os, re, secrets, shlex, signal, socket, subprocess
import struct, threading, time, urllib.error, urllib.request, zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qsl, quote, unquote, urlsplit

DIR, REPORT, HEADER = "user-profiles-check", "user-profiles-report.html", "anthropic-user-profile-id"
STATE, MARK = os.path.join(DIR, ".state"), os.path.join(DIR, "started")
API, BAD_ID, NO_KEY = "https://api.anthropic.com", "not-a-profile-id", "sk-ant-placeholder-not-a-key"
DOCS = "https://platform.claude.com/docs/en/manage-claude"
CASES = ["spoof-header", "spoof-body", "suspended", "own-key"]
PLAIN = {"spoof-header": "a caller's own ID in the header", "spoof-body": "a caller's own ID in the body", "suspended": "a suspended customer",
         "own-key": "a customer's own key", "refused": "a job where one of two customers is refused", "untagged": "sends no ID", "no-path": "can't send an ID",
         "dont-touch": "left alone"}
UNPROVEN = {"partial": "passed, but not fully as in production", "dry": "dry run only", "not run": "not run", "no real ID": "no real ID tried"}
CHECKS = ["tests", "lint", "types", "backfill dry run", "erasure"]
MODEL_PATHS = ("/messages", "/messages/count_tokens", "/messages/batches", "/chat/completions")
CLOUD = re.compile(r"((bedrock|anthropic)[\w.-]*\.(amazonaws\.com(\.cn)?|api\.aws)|\.googleapis\.com|\.ai\.azure\.com)(:\d+)?$")
CLOUD_PATH = re.compile(r"/model/([^/]+)/(?:invoke|invoke-with-response-stream|(converse(?:-stream)?))$|/models/([^/:]+):(?:raw|streamRaw)Predict$")
SHIPPED = ["migrate", "backfill dry run", "backfill", "erasure"]
KINDS = ["bug", "decision", "release needed", "rollout step", "unplanned change", "left behind"]
REASONS = ["own use", "other provider", "customer's key", "cloud platform", "hosted gateway", "managed agents",
           "several customers", "customer unknown"]
NO_ID_NEEDED = ["own use", "other provider", "customer's key"]
ANSWERS = [("offers_zdr", "zero data retention"), ("required", "whether profiles are required")]
CLIENT = re.compile(r"(?<!class )\b(Async|Chat|create)?Anthropic(Bedrock\w*|Vertex\w*|Foundry\w*|A[Ww][Ss]\w*|GoogleCloud\w*|Client)?(\(|::)|"
                    r"anthropic\.NewClient|AnthropicOkHttp")
EGRESS = re.compile(r"(?i:\bmessages(\(\))?(\.with_\w+)?(\.|->|::)(create|stream|parse|new)\w*\()|\bant \S*messages")
PAYLOAD, SENDS = re.compile(r"['\"]messages['\"]\s*:"), re.compile(r"(?i)(post|request|fetch|send\w*)\(")
CALL = (r"(?i:\bmessages(\(\))?(\.with_\w+)?(\.|->|::)(create|stream|parse|count_?tokens|new|batches(\(\))?(\.|->)(create|new))\w*\(|"
        r"completions(\(\))?(\.|->)(create|parse|stream|new)\w*\(|tool_?runner\(|\.\w*(anthropic|claude)_?(messages|completion|chat)\w*\()|\ba?completion\(|\bant \S*messages|"
        r"(?i:\bbeta(\(\))?\.(sessions|deployments)(\(\))?\.(create|new)\(|\binvoke_?model\w*\(|\.converse(_?stream)?\(|\bconverse(stream)?command\()|"
        r":(raw|streamRaw)Predict|\b(generate|stream)(Text|Object)\(|['\"`}/](v1/messages|chat/completions)|\.messages\s*$")
DEFINES = re.compile(r"\b(?:def|function\*?|func(?: \([^)]*\))?|fn)\s+(\w+)|^export (?:const|let|var) (\w+)|^\s*(?:const|let|var)\s+(\w+)[^=]*=\s*"
                     r"(?:async\b|\(|function)|^\s*(?:(?:public|private|protected|static|async)\s+)+(\w+)\(|"
                     r"^\s*(?!if\b|for\b|while\b|switch\b|catch\b)(\w+)\([^;{]*\)[^;=]*\{\s*$")
# Loaded into each Python and Node process the script starts. They log and block below the proxy settings.
WATCH_PY = '''import functools, ipaddress, json, os, socket, sys, threading, time
from importlib.machinery import PathFinder
from importlib.util import module_from_spec
W = json.load(open(os.environ["PROFILE_CHECK_WATCH"]))
def note(text):
    with open(W["log"], "a") as f: f.write(text + "\\n")
once = functools.lru_cache(None)(note)
EVENTS = {"socket.connect": 1, "socket.sendto": 1, "socket.sendmsg": 1, "socket.getaddrinfo": 0, "socket.gethostbyname": 0}
def audit(event, args):
    if event not in EVENTS: return
    if event == "socket.connect" and args[0].type == socket.SOCK_DGRAM and sys._getframe(1).f_code is PROBE: return
    to = args[1] if EVENTS[event] else args + (None,)
    if not isinstance(to, tuple) or to[0] is None: return
    host = (to[0].decode() if isinstance(to[0], bytes) else str(to[0])).lower().rstrip(".")
    try: ip = ipaddress.ip_address(host.split("%")[0]); ip = getattr(ip, "ipv4_mapped", None) or ip
    except ValueError: ip = None
    if ip is None and "." not in host and EVENTS[event]:
        try: ip = ipaddress.ip_address(socket.gethostbyname(host))
        except OSError: pass
    local = host in ("localhost", socket.gethostname().lower()) or (ip and (ip.is_loopback or ip.is_unspecified))
    name = "%s:%s" % ("local" if local else host, to[1])
    claude = name in W["claude"] or host.endswith(("anthropic.com", "claude.com"))
    named = name in W["allow"] or (to[1] is None and any(a.startswith(host + ":") for a in W["allow"]))
    if claude or (not W["online"] and not named and (ip.is_global if ip else "." in host)):
        if event != "socket.connect" or args[0].type != socket.SOCK_DGRAM: note("blocked %s:%s" % (host, to[1]))
        raise OSError("profile_check blocked " + host)
    if (ip is None or ip.is_private) and str(to[1]).isdigit() and (not local or int(to[1]) < 32768): once("reached " + name)
@functools.lru_cache(None)
def listed(name): return W["files"].get(os.path.abspath(name))
def line(frame, event, arg):
    place = "%s:%d" % (listed(frame.f_code.co_filename), frame.f_lineno)
    if event == "line" and place in W["calls"]: note("ran " + place)
    return line
connect = socket.socket.connect
def probe(self, to): connect(self, to); self.shutdown(socket.SHUT_WR)
PROBE = probe.__code__
def quiet_connect(self, to):  # code finds its own address by connecting a UDP socket; let it, but send nothing
    try: return connect(self, to)
    except OSError as e:
        if self.type != socket.SOCK_DGRAM or "profile_check" not in str(e): raise
    probe(self, to)
socket.socket.connect = quiet_connect
sys.addaudithook(audit)
note("started python")
if W["trace"]:
    @functools.lru_cache(99)
    def entered(name, moment): note("entered " + name)
    def trace(frame, event, arg):
        if listed(frame.f_code.co_filename): return entered(listed(frame.f_code.co_filename), int(time.time() * 5)) or line
    threading.settrace(trace); sys.settrace(trace)
theirs = PathFinder.find_spec("sitecustomize", [p for p in sys.path if p != os.path.dirname(__file__)])
if theirs: theirs.loader.exec_module(module_from_spec(theirs))
'''
WATCH_JS = '''if (!process.env.PROFILE_CHECK_WATCH) return;
const fs = require("fs"), net = require("net"), udp = require("dgram").Socket.prototype;
const W = JSON.parse(fs.readFileSync(process.env.PROFILE_CHECK_WATCH)), note = text => fs.appendFileSync(W.log, text + "\\n");
const near = ip => /^(127\\.|0\\.0\\.0\\.0$|::1?$|10\\.|192\\.168\\.|169\\.254\\.|100\\.(6[4-9]|[7-9]\\d|1[01]\\d|12[0-7])\\.|172\\.(1[6-9]|2\\d|3[01])\\.|f[cde])/.test(ip.replace("::ffff:", ""));
const said = new Set();
function blocked(given, port, quiet) {
  const host = String(given || "localhost").toLowerCase().replace("::ffff:", "");
  const local = /^(localhost|127(\\.\\d+){3}|0\\.0\\.0\\.0|::1?)$/.test(host) || host === require("os").hostname().toLowerCase();
  const name = (local ? "local" : host) + ":" + port, inside = local || (net.isIP(host) ? near(host) : !/[.]|^(0x[\\da-f]+|\\d+)$/.test(host));
  const no = W.claude.includes(name) || /(anthropic|claude)\\.com\\.?$/.test(host) || !(inside || W.online || W.allow.includes(name));
  const line = no ? "blocked " + host + ":" + port : "reached " + name;
  if (no || (!quiet && (!local || port < 32768) && !said.has(line))) said.add(line), note(line);
  return no && new Error("profile_check blocked " + host);
}
note("started node");
const connect = net.Socket.prototype.connect, send = udp.send, udpConnect = udp.connect;
net.Socket.prototype.connect = function (...args) {
  const first = Array.isArray(args[0]) ? args[0][0] : args[0];
  const to = typeof first === "object" ? first : { port: first, host: args[1] };
  if (to && !to.path && Number(to.port)) {
    const error = blocked(typeof to.host === "string" ? to.host : "", to.port);
    if (error) return process.nextTick(() => this.destroy(error)), this;
    this.once("lookup", (_, ip) => { const late = typeof ip === "string" && !near(ip) && blocked(ip, to.port); if (late) this.destroy(late); });
  }
  return connect.apply(this, args);
};
for (const api of [require("dns"), require("dns").promises])
  for (const name of Object.keys(api).filter(n => /^(resolve|lookup$)/.test(n))) {
    const real = api[name];
    api[name] = function (host, ...rest) {
      const error = !W.allow.some(a => a.startsWith(String(host).toLowerCase() + ":")) && blocked(host, 53, name === "lookup"), done = rest[rest.length - 1];
      if (error && typeof done === "function") return process.nextTick(done, error);
      return error ? Promise.reject(error) : real.call(this, host, ...rest);
    };
    for (const mark of Object.getOwnPropertySymbols(real)) api[name][mark] = real[mark];
  }
for (const [name, real] of [["send", send], ["connect", udpConnect]])
  udp[name] = function (...args) {
    const at = args.findIndex((a, i) => i && typeof a === "string"), done = args[args.length - 1];
    const error = at > 0 && blocked(args[at], args[at - 1]);
    if (error && typeof done === "function") return process.nextTick(done, error);
    if (error) throw error;
    return real.apply(this, args);
  };
'''
SKIP_HEADERS = {"host", "content-length", "connection", "transfer-encoding", "accept-encoding", "expect",
                "keep-alive", "te", "upgrade", "proxy-authorization", "proxy-connection"}
QUIET, TIMEOUT = 1.0, 600
APPROVED = globals().get("APPROVED", False)  # set by Claude Code when it starts a send the user approved
INSTALL = re.compile(r"([\w./-]*/)?(py(thon[\d.]*)? -m )?(pip[\d.]*|uv( pip| tool)?|poetry|pipx|pipenv|pdm|rye|pixi|conda|mamba|npm|pnpm|yarn|bun|"
                     r"deno|bundle|gem|go( mod)?|cargo|composer|dotnet|mvnw?)( -[\w=./-]+( [\w./-]+)?)* (install|add|ci|sync|"
                     r"download|restore|fetch|get|require)\b(?:[^;&|\n$`<>'\"]|'[^'\n]*'|\"[^\"$`\\\n]*\")*")
UNWATCHED = re.compile(r"(?<![\w.])(?i:py(?:thon|py)?)[\d.]*(?: -[WX] ?\S+| --[\w-]+(?: \w+)?| -\w+)* (-[a-zA-Z]*[IES]\w*\b|\$)|\$\(|`|[\w-]\$[\w{]|\b(PYTHONPATH|NODE_OPTIONS)=(?!\$(\2\b|\{\2\}))|\bPROFILE_CHECK_(WATCH|URL|"
                       r"SPOOF|OWN_KEY|CLOUD_KEY|CASE|ID_\w+|WORD_\w+)=|(?i:\b\w*(https?|all|no|use_env)_proxy)=|"
                       r"(?<![\w.-])env -|--noproxy|(?<![\w.-])(unset|export -n)\s")
UNWATCHED_HELP = ("python -I, -E or -S, env with an option, --noproxy, unset, $(...) or backticks, or setting a proxy variable or one of the script's own can turn off the "
                  "script's watch on hosts. To PYTHONPATH and NODE_OPTIONS, only append: PYTHONPATH=$PYTHONPATH:src")
SEEN_SECRETS, BLOCKED, REACHED, SCRATCH, LOCK, FOUND = set(), set(), set(), [], [], {}


def scrub(text, tokens=True):
    """Masks credentials and long tokens other than profile and batch IDs, and drops control characters."""
    for secret in sorted(list(SEEN_SECRETS), key=len, reverse=True):
        text = text.replace(secret, "[hidden]")
    text = re.sub(r"\x1b\[[\d;]*[A-Za-z]", "", text)
    text = re.sub(r"(://[^\s/:@]*:)[^\s/@]+@|(?<![^\W_])((?:password|passwd|secret|token|api[_-]?key)['\"]?[ \t]*[=:][ \t]*)\S+",
                  lambda found: (found[1] or found[2]) + "[hidden]" + "@" * bool(found[1]), text, flags=re.I)
    text = re.sub(r"\bsk-[\w-]{8,}", "[hidden]", text)
    if tokens:
        text = re.sub(r"(?<![\w+=-])(?!(?:uprof|msgbatch)_(?:[a-z]+_)?[A-Za-z0-9]+(?![\w+=-]))"
                      r"(?=[\w+=-]*\d)[\w+=-]{36,}", "[hidden]", text)
    return re.sub(r"[\x00-\x08\x0b-\x1f\x7f-\x9f]", "", text)


def say(text=""):
    try:
        print(text, flush=True)
    except OSError:  # the terminal closed; the run still has to clean up
        pass


def unwatched(command):
    return UNWATCHED.search(re.sub(r"[ \t]+", " ", re.sub(r"['\"\\]", "", command)))


def many(number, noun):
    return "%d %s%s" % (number, noun, "" if number == 1 else "s")


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def gaps(row):
    """What the plan says differs from production between the entry point and Claude."""
    if not row["run"]:
        return []
    return ["started at a helper"] * (row["starts_at"] == "helper") + [
        "stand-in at " + place for place in row["stand_ins"]] + [
        "%s %s, production has %s" % tuple(text.split()) for text in row["production_differs"]]


def load_plan():
    def need(ok, what):
        if not ok:
            sys.exit("plan.json: " + what)

    def lines(value):
        return isinstance(value, list) and all(isinstance(v, str) and 0 < len(v) <= 200 for v in value)

    try:
        with open(os.path.join(DIR, "plan.json"), encoding="utf-8") as f:
            plan = json.load(f)
        shown = re.sub(r"\\\\", "", json.dumps(plan, ensure_ascii=False, default=str) if not isinstance(plan, dict) else json.dumps(
            dict(plan, rows=[{k: v for k, v in dict(r).items() if k != "replies"} for r in plan.get("rows") or []]),
            ensure_ascii=False))
        need(shown.isprintable() and not re.search(r"\\[ubfnrt]", shown), "no control characters outside replies")
    except (OSError, TypeError, ValueError) as e:
        sys.exit("Can't read %s/plan.json (run this from the project root): %s" % (DIR, e))

    def inside(path):
        return not re.match(r"[/\\~]|\w:", path) and ".." not in re.split(r"[/\\]", path)

    def places(value, what):
        need(lines(value), what + " must be a list of file:line")
        for place in value:
            need(re.fullmatch(r".+:\d+", place) and inside(place) and os.path.isfile(place.rsplit(":", 1)[0]),
                 place + " is not file:line in this project")

    for key in ("setting", "key"):
        need(isinstance(plan.get(key), str) and re.fullmatch(r"[\w.:-]{0,80}", plan[key], re.A),
             key + " must be one name: letters, digits, _ . : or -, no spaces")
    need(not re.match(r"(?i)(PYTHON|NODE_|PROFILE_CHECK_)|PATH$|\w*_proxy$", plan["key"]), "key must name the API key's variable")
    for key in ("setup", "teardown", "profile", "unknown"):
        need(key in plan and isinstance(plan[key], (str, type(None))), key + " must be a command or null")
    for key in ("hosts", "allow", "ignore", "scratch", "wrappers", "needs", "unread_docs"):
        need(lines(plan.get(key)) and not any(" " in v for v in plan[key]), key + " must be a list, with no spaces")
    places(plan.get("stubs"), "stubs")
    need(isinstance(plan.get("own_keys"), bool) and all(re.fullmatch(r"\w+", w) for w in plan["wrappers"]),
         "own_keys is true or false, and wrappers are function names")
    need(all(isinstance(plan.get(key, ""), (bool, type(None))) for key in ("offers_zdr", "required")),
         "offers_zdr and required must each be true, false or null. Ask the user whether they offer zero data retention to "
         "their customers, and whether profiles are required for them.")
    need(re.fullmatch(r"(%s/[\w/#.-]+)?" % re.escape(DOCS), str(plan.get("zdr_page"))), 'zdr_page is "" or a page under ' + DOCS)
    need(isinstance(plan.get("skips"), list) and all(
        isinstance(k, dict) and isinstance(k.get("at"), str) and k.get("reason") in REASONS + ["not a Claude call", "unused", "not checked"]
        for k in plan["skips"]), "each skip needs at and a reason: not a Claude call, unused, not checked, " + ", ".join(REASONS))
    commands = [plan["setup"], plan["teardown"], plan["profile"], plan["unknown"]] + [r.get("run") for r in plan.get("rows") or [] if isinstance(r, dict)]
    need(not any(unwatched(str(c)) for c in commands + list(dict(plan.get("checks") or {}).values())),
         UNWATCHED_HELP)
    need(isinstance(plan.get("flags"), list) and all(isinstance(f, dict) and f.get("kind") in KINDS and isinstance(
        f.get("what"), str) and 0 < len(f["what"].split()) <= 8 and len(f["what"]) <= 100 for f in plan["flags"]),
         "each flag needs what (up to 8 words, 100 characters) and a kind: " + ", ".join(KINDS))
    for flag in plan["flags"]:
        release = re.search(r"(?i)\b(publish|install|image|packag|ship|releas|version|(re)?build|docker|pypi|npm|wheel|fork|upstream|sdk|librar|depend)", flag["what"]) or re.search(
            r"(?i)(^|/)(\S*dockerfile\S*|pyproject\.toml|setup\.py|requirements\S*|package\S*\.json|\S+\.lock|go\.mod|gemfile\S*):", str(flag.get("at")))
        rollout = not release and re.search(r"(?i)\b(migrat|backfill|db upgrade|turn|enabl|setting|key|link|schedul)", flag["what"])
        need(flag["kind"] != "release needed" or release or not re.search(r"(?i)\b(migrat|backfill|db upgrade)", flag["what"]),
             "release needed is for code that production installs from a published copy. A migration or backfill is a rollout step")
        need(flag["kind"] != "rollout step" or rollout, flag["what"] + ": a rollout step is a migration, backfill, schedule, link, key or "
             "setting. If production installs this code from a published copy, the kind is release needed")
    places([flag.get("at") for flag in plan["flags"]], "each flag's at")
    need(plan["hosts"] and all(re.fullmatch(r"[\w.-]+:\d+", h) for h in plan["hosts"]), "hosts needs host:port")
    need(len(plan["hosts"] + plan["allow"]) <= 20 and all(plain_name(h.rsplit(":", 1)[0]) for h in plan["hosts"] + plan["allow"]),
         "hosts and allow are looked up before the user approves anything, so they take at most 20 names of up to 100 characters, "
         "with no long random string in a name")
    for host in plan["hosts"] + plan["allow"]:
        need(host.isascii() and (not re.search(r"(anthropic|claude)\.(com|ai)(?![a-z])", host, re.I)
                                 or re.search(r"(^|\.)(anthropic\.com|claude\.(com|ai))\.?:", host, re.I)),
             host + " looks like an Anthropic host but isn't one, so the plan can't list it")
    for host in plan["allow"] + plan["ignore"]:
        need(re.fullmatch(r"[\w.-]+:\d+", host) and not re.search(r"(anthropic|claude)\.com\.?:", host, re.I),
             host + " must be host:port, and not an Anthropic host")
    for key, names in (("checks", CHECKS), ("shipped", SHIPPED)):
        need(isinstance(plan.get(key), dict) and sorted(plan[key]) == sorted(names), key + " needs " + ", ".join(names))
        for name, run in plan[key].items():
            need(run is None or (isinstance(run, str) and not re.search(r"[|;\n]|(?<!&)&(?!&)|(^|\s)#", run)),
                 name + " must be one unfiltered command (no |, ;, #, single & or 2>&1; output is already saved), or null")
    for name in CHECKS[3:]:
        run, ships = plan["checks"][name], plan["shipped"][name]
        need(not run or (ships and re.fullmatch(
            r"(cd \S+ && |env |\w+=\S* |timeout \d+ |npx |\./\S+ |(?!echo |printf )(\S+ ){1,2}(run|exec) (-\S+ )*(\S+ )??|"
            r"(?!echo |printf )(\S+ ){0,3}\S*%s/\S+ (\S+ )*?)*%s( .*)?" % (
            DIR, re.escape(ships)), run) and not re.search(r"\b(\w{0,4}test|jest|mocha|rspec)\b|tests?/|\btest_|" + DIR, ships)),
             "the %s check is the shipped command (not a test), after only cd, variables, a launcher or a driver file" % name)
    need(isinstance(plan.get("rows"), list), "rows must be a list")
    for row in plan["rows"]:
        name = row.get("entry") if isinstance(row, dict) else None
        need(isinstance(name, str) and 0 < len(name) <= 60 and name == " ".join(name.split()) and row.get("calls"), "each row needs calls and an entry name "
             "of up to 60 characters")
        places(row["calls"], name + ": calls")
        need(len(name.split()) <= 6 and not re.search(r"(^|\s)(proven|verified|passed|confirmed|safe|all|every)\b", name, re.I),
             name + ": an entry is a name of up to 6 words, with no claim such as proven, verified or all")
        need(row.get("status") in ("tagged", "untagged", "dont-touch", "no-path"), name + ": unknown status")
        need(row["status"] == "tagged" or row.get("reason") in REASONS, name + ": reason is one of " + ", ".join(REASONS))
        need("run" in row and isinstance(row["run"], (str, type(None))), name + ": run must be a command or null")
        if row["run"]:
            places(row.get("stand_ins"), name + ": stand_ins")
            need(row.get("starts_at") in ("entry", "helper") and lines(row.get("production_differs")) and all(
                re.fullmatch(r"\S{1,60} \S{1,30} \S{1,30}", d) for d in row["production_differs"]),
                name + ': starts_at is entry or helper; production_differs holds lines like "litellm 1.2.0 1.3.0"')
            need(repr(row.get("customers")) in ("1", "2") and lines(row.get("skip", [])) and set(row.get("skip", []))
                 <= set(CASES) and isinstance(row.get("replies", []), list), name + ": customers is 1 or 2, skip lists cases (%s), replies is a list" % ", ".join(CASES))
    for key in ("entry", "run"):
        values = [row[key] for row in plan["rows"] if row[key]]
        need(len(values) == len(set(values)), "two rows share one %s: give each entry point and mode its own" % key)
    SCRATCH.extend(path.replace(os.sep, "/") + "/" for path in map(os.path.normpath, plan["scratch"]))
    kept = [DIR + "/plan.json"] + [call.rsplit(":", 1)[0] for row in plan["rows"] for call in row["calls"]]
    for path in SCRATCH:
        need(inside(path), path + ": scratch paths must be inside the project")
        need(path != "./" and not any((os.path.normpath(k).replace(os.sep, "/") + "/").startswith(path) for k in kept),
             path + " holds the project's code: list a narrower path under scratch")
    return plan


def git(*args):
    try:
        done = subprocess.run(["git", "-c", "core.fsmonitor=false", "-c", "safe.directory=*"] + list(args), stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL)
        return done.stdout.decode("utf-8", "surrogateescape") if done.returncode == 0 else None
    except OSError:
        return None


def project_files():
    def walk(top):
        for folder, dirs, names in os.walk(top):
            dirs[:] = [d for d in dirs if d[0] != "." and d not in
                       ("node_modules", "__pycache__", "venv", "dist", "build", "target")]
            for name in names:
                yield os.path.relpath(os.path.join(folder, name)).replace(os.sep, "/")

    listed = git("ls-files", "-z", "-co", "--exclude-standard")
    names = set(listed.split("\0") if listed is not None else walk("."))
    if DIR + "/plan.json" not in names:
        sys.exit("Take %s out of the git ignore rules: its files are part of what is checked." % DIR)
    tracked = set((git("ls-files", "-z") or "").split("\0"))
    return sorted(n for n in names if os.path.isfile(n) and n not in (DIR + "/plan.json", DIR + "/started", REPORT)
                  and not os.path.basename(n).startswith((".env", ".gitignore"))
                  and (n in tracked or not (n + "/").startswith(tuple(SCRATCH))))


def source_hash():
    total = hashlib.sha256()
    for name in project_files() + [__file__]:
        with open(name, "rb") as f:
            total.update(os.fsencode(os.path.relpath(name)) + b"\0" + hashlib.sha256(f.read()).digest())
    return total.hexdigest()


def stamp(plan, source, row):
    """Changes when the project, the plan's commands or this row change."""
    return digest([source, row] + [plan[k] for k in ("setting", "key", "setup", "teardown", "profile", "allow",
                                                     "scratch", "stubs", "hosts", "own_keys")])


def approval(plan, source):
    """Also changes when the ignore list or a .env file does, going by its size and time so that no secret is read."""
    files = [(f.name, f.stat().st_size, int(f.stat().st_mtime)) for f in os.scandir(".")
             if f.name.startswith(".env") and os.path.exists(f.path)]
    return digest([stamp(plan, source, plan["rows"]), plan["ignore"], sorted(files)])


def load_state():
    os.makedirs(STATE, mode=0o700, exist_ok=True)
    with open(os.path.join(STATE, ".gitignore"), "w") as f:
        f.write("*\n")
    LOCK.append(open(os.path.join(STATE, "lock"), "w"))
    try:
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(LOCK[0].fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(LOCK[0], fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        sys.exit("Another profile_check.py command is running. Wait for it to end.")
    try:
        with open(os.path.join(STATE, "state.json"), encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return {"armed": None, "dry": {}, "sent": {}, "runs": [], "checks": {}, "before": {}, "history": {},
                "wrappers": [], "files": {}, "reset": os.path.exists(MARK)}


def save(state):
    state["blocked"] = sorted(BLOCKED.union(state.get("blocked", [])))
    state["reached"] = sorted(REACHED.union(state.get("reached", [])))
    path = os.path.join(STATE, "state.json")
    with open(path + ".new", "w", encoding="utf-8") as f:
        json.dump(state, f)
    os.replace(path + ".new", path)


def sample(schema, text, root, depth=0):
    """A value that fits a JSON schema, so that later steps of a job still run."""
    schema = schema if isinstance(schema, dict) else {}
    ref = schema.get("$ref")
    if isinstance(ref, str) and depth < 8:
        target = root
        for part in ref.lstrip("#/").split("/"):
            target = target.get(part, {}) if isinstance(target, dict) else {}
        return sample(target, text, root, depth + 1)
    options = schema.get("anyOf") or schema.get("oneOf") or schema.get("allOf")
    if options and depth < 8:
        return sample(options[0], text, root, depth + 1)
    if "const" in schema or schema.get("enum"):
        return schema["const"] if "const" in schema else schema["enum"][0]
    kind = schema.get("type")
    kind = kind[0] if isinstance(kind, list) and kind else kind
    if kind == "array":
        return [sample(schema.get("items"), text, root, depth + 1)] if depth < 8 else []
    if kind == "object" or "properties" in schema:
        return {k: sample(v, text, root, depth + 1) for k, v in schema.get("properties", {}).items() if depth < 8}
    return {"integer": 1, "number": 1, "boolean": True, "null": None}.get(kind, text)


def fake_block(body, reply, text):
    """The reply's one content block: the row's own reply, a forced tool call, schema-shaped JSON or text."""
    tools = [t.get("function", t) for t in body.get("tools") or [] if isinstance(t, dict)]
    choice = body.get("tool_choice")
    choice = choice if isinstance(choice, dict) else {"type": choice}
    forced = choice.get("name") or (choice.get("function") or {}).get("name")
    if reply is None and tools and (forced or choice.get("type") in ("any", "required")):
        tool = next((t for t in tools if t.get("name") == forced), tools[0])
        schema = tool.get("input_schema") or tool.get("parameters")
        reply = {"tool": tool.get("name"), "input": sample(schema, text, schema)}
    if isinstance(reply, dict):
        return {"type": "tool_use", "id": "toolu_" + secrets.token_hex(8), "name": reply.get("tool"),
                "input": reply.get("input", {})}
    form = ((body.get("output_config") or {}).get("format") or body.get("output_format")
            or (body.get("response_format") or {}).get("json_schema") or {})
    if reply is None and form.get("schema"):
        reply = json.dumps(sample(form["schema"], text, form["schema"]))
    return {"type": "text", "text": text if reply is None else str(reply)}


def fake_message(body, block):
    return {"id": "msg_" + secrets.token_hex(8), "type": "message", "role": "assistant", "model": body.get("model"),
            "content": [block], "stop_reason": "tool_use" if block["type"] == "tool_use" else "end_turn",
            "stop_sequence": None, "usage": {"input_tokens": 1, "output_tokens": 1}}


def aws_frame(name, event):
    """One message of Amazon Bedrock's binary event stream."""
    headers = b"".join(bytes([len(k)]) + k + b"\x07" + struct.pack(">H", len(v)) + v for k, v in (
        (b":event-type", name.encode()), (b":content-type", b"application/json"), (b":message-type", b"event")))
    payload = json.dumps(event).encode()
    start = struct.pack(">II", 16 + len(headers) + len(payload), len(headers))
    message = start + struct.pack(">I", zlib.crc32(start)) + headers + payload
    return message + struct.pack(">I", zlib.crc32(message))


def signature_fits(secret, method, path, query, headers, raw):
    """Whether an AWS Signature Version 4 still matches the request. It doesn't once the body or a signed header changes."""
    found = re.search(r"Credential=[^/]+/(\S+?),\s*SignedHeaders=(\S+?),\s*Signature=(\w+)", headers.get("authorization", ""))
    if not found:
        return False
    key = ("AWS4" + secret).encode()
    for part in found[1].split("/"):
        key = hmac.new(key, part.encode(), "sha256").digest()
    pairs = sorted((quote(k, safe="-_.~"), quote(v, safe="-_.~")) for k, v in parse_qsl(query[1:], keep_blank_values=True))
    signed = "".join("%s:%s\n" % (n, ",".join(" ".join(v.split()) for v in headers.get_all(n, []))) for n in found[2].split(";"))
    payload = "UNSIGNED-PAYLOAD" if headers.get("x-amz-content-sha256") == "UNSIGNED-PAYLOAD" else hashlib.sha256(raw).hexdigest()
    for spelled in (quote(path, safe="/~"), path):  # SDKs differ in whether they encode the path again
        text = "\n".join([method, spelled, "&".join("%s=%s" % p for p in pairs), signed, found[2], payload])
        text = "\n".join(["AWS4-HMAC-SHA256", headers.get("x-amz-date", ""), found[1], hashlib.sha256(text.encode()).hexdigest()])
        if hmac.compare_digest(hmac.new(key, text.encode(), "sha256").hexdigest(), found[3]):
            return True
    return False


def from_converse(body):
    """The fields of a Converse request that the check reads, as a Messages request has them."""
    extra, config = body.get("additionalModelRequestFields"), body.get("toolConfig") or {}
    fields = dict(extra) if isinstance(extra, dict) else {}
    specs = [t["toolSpec"] for t in config.get("tools") or [] if "toolSpec" in t]
    if specs:
        fields["tools"] = [{"name": s.get("name"), "input_schema": s.get("inputSchema", {}).get("json")} for s in specs]
    for kind, choice in (config.get("toolChoice") or {}).items():
        fields["tool_choice"] = dict(choice, type=kind)
    form = (body.get("outputConfig") or {}).get("textFormat")
    if form:
        fields["output_format"] = {"schema": json.loads(form["structure"]["jsonSchema"]["schema"])}
    return fields


def converse_reply(path, block):
    """Returns the content type and content of a Converse reply."""
    tool = block["type"] == "tool_use" and {"toolUseId": block["id"], "name": block["name"]}
    stop = {"stopReason": "tool_use" if tool else "end_turn"}
    counts = {"usage": {"inputTokens": 1, "outputTokens": 1, "totalTokens": 2}, "metrics": {"latencyMs": 1}}
    if not path.endswith("-stream"):
        content = {"toolUse": dict(tool, input=block["input"])} if tool else {"text": block["text"]}
        return "application/json", json.dumps({"output": {"message": {"role": "assistant", "content": [content]}}, **stop, **counts})
    first = {"contentBlockIndex": 0}
    delta = {"toolUse": {"input": json.dumps(block["input"])}} if tool else {"text": block["text"]}
    events = [("messageStart", {"role": "assistant"})] + [("contentBlockStart", dict(first, start={"toolUse": tool}))] * bool(tool)
    events += [("contentBlockDelta", dict(first, delta=delta)), ("contentBlockStop", first), ("messageStop", stop), ("metadata", counts)]
    return "application/vnd.amazon.eventstream", b"".join(aws_frame(*e) for e in events)


def fake_reply(path, body, block):
    """Returns the content type and content of a Messages or Chat Completions reply."""
    tool, stream = block["type"] == "tool_use", body.get("stream") or path.endswith((":streamRawPredict", "-response-stream"))
    if path.endswith("/chat/completions"):
        message = {"role": "assistant", "content": None if tool else block["text"]}
        if tool:
            message["tool_calls"] = [{"index": 0, "id": block["id"], "type": "function", "function": {
                "name": block["name"], "arguments": json.dumps(block["input"])}}]
        reply = {"id": "chatcmpl-check", "object": "chat.completion" + (".chunk" if stream else ""),
                 "created": int(time.time()), "model": body.get("model"),
                 "usage": {"prompt_tokens": 1, "completion_tokens": 1, "total_tokens": 2},
                 "choices": [{"index": 0, "delta" if stream else "message": message,
                              "finish_reason": "tool_calls" if tool else "stop"}]}
        events = [reply]
    else:
        reply = fake_message(body, block)
        delta = ({"type": "input_json_delta", "partial_json": json.dumps(block["input"])} if tool
                 else {"type": "text_delta", "text": block["text"]})
        events = [{"type": "message_start", "message": dict(reply, content=[], stop_reason=None)},
                  {"type": "content_block_start", "index": 0,
                   "content_block": dict(block, input={}) if tool else dict(block, text="")},
                  {"type": "content_block_delta", "index": 0, "delta": delta},
                  {"type": "content_block_stop", "index": 0},
                  {"type": "message_delta", "delta": {"stop_reason": reply["stop_reason"], "stop_sequence": None},
                   "usage": reply["usage"]}, {"type": "message_stop"}]
    if not stream:
        return "application/json", json.dumps(reply)
    if path.endswith("-response-stream"):
        return "application/vnd.amazon.eventstream", b"".join(
            aws_frame("chunk", {"bytes": base64.b64encode(json.dumps(e).encode()).decode()}) for e in events)
    text = "".join(("event: %s\n" % e["type"] if "type" in e else "") + "data: %s\n\n" % json.dumps(e) for e in events)
    return "text/event-stream", text + ("" if "type" in reply else "data: [DONE]\n\n")


class Gate(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def answer(self, status, text, kind="application/json"):
        data = text if isinstance(text, (str, bytes)) else json.dumps(text)
        data = b"" if self.command == "HEAD" else data if isinstance(data, bytes) else data.encode()
        self.send_response(status)
        for name, value in (("content-type", kind), ("content-length", len(data)), ("x-should-retry", "false")):
            self.send_header(name, str(value))
        self.end_headers()
        self.wfile.write(data)

    def fail(self, status, message):
        self.answer(status, {"type": "error", "error": {"type": "api_error", "message": "profile_check: " + message}})

    def body(self):
        if "chunked" not in self.headers.get("transfer-encoding", "").lower():
            return self.rfile.read(int(self.headers.get("content-length") or 0))
        data = b""
        while True:
            size = int(self.rfile.readline().split(b";")[0], 16)
            data += self.rfile.read(size)
            self.rfile.readline()
            if not size:
                return data

    def relay(self, target, first):
        """Serves a proxy request: passes it to an allowed host and refuses any other."""
        run, self.close_connection = self.server.run, True
        temporary = re.fullmatch(r"(localhost|127\.0\.0\.1):(3[3-9]|[4-6]\d)\d{3}", target)  # a helper the application started
        found = addresses(*target.rsplit(":", 1)) if run.stubs_allowed or temporary else set()
        stub = any(a == "local" for a, _ in found) and not any(
            found & addresses(*h.rsplit(":", 1)) for h in run.plan["hosts"])
        if not stub and target not in run.plan["allow"] + [run.address]:
            BLOCKED.add(scrub(target)[:80])
            if target not in run.plan["ignore"]:
                run.job["problems"].add("tried to reach %s around the check" % scrub(target)[:80])
            return self.fail(403, target + " is not in the plan's allow list")
        host, port = target.rsplit(":", 1)
        ips = looked_up(host)
        if any(ip.is_global for ip in ips):
            BLOCKED.add(target)
            run.job["problems"].add("%s is on the internet, and allow opens only local or private services: stub it, "
                                    "or move it to ignore" % target)
            return self.fail(403, target + " is on the internet")
        for ip in ips + [None]:
            if not ip:
                FOUND.pop(host, None)  # the service may have moved
                return self.fail(502, "can't reach " + target)
            try:
                far = socket.create_connection((str(ip), int(port)), 10)
                break
            except OSError:
                pass
        REACHED.update(set() if run.stubs_allowed and stub and int(port) > 32767 else {target} - {run.address})
        far.settimeout(None)
        (far.sendall if first else self.wfile.write)(first or b"HTTP/1.1 200 OK\r\n\r\n")

        def pump(read, write):
            try:
                for data in iter(lambda: read(65536), b""):
                    write(data)
                far.shutdown(socket.SHUT_WR)
            except (OSError, ValueError):
                pass

        threading.Thread(target=pump, args=(self.rfile.read1, far.sendall), daemon=True).start()
        if b"\r\nConnection: close\r\n" in first:  # tell the client too, or it reuses the closed connection
            head = b""
            while b"\r\n\r\n" not in head or head.startswith(b"HTTP/1.1 100"):
                if head.startswith(b"HTTP/1.1 100") and b"\r\n\r\n" in head:
                    head = head.split(b"\r\n\r\n", 1)[1]
                    continue
                more = far.recv(65536)
                if not more:
                    break
                head += more
            top, gap, body = head.partition(b"\r\n\r\n")
            if run.job["case"] == "normal" and not run.job["row"].get("fallback") and self.command == "POST" and re.match(rb"HTTP/1.. [45]", top) and re.search(
                    r"messages|completions|invocations|chat|generate", self.path):
                run.job["problems"].add("%s answered %s to POST %s" % (
                    target, top[9:12].decode(), scrub(urlsplit(self.path).path)[:60]))
            self.wfile.write(re.sub(rb"(?im)^connection:.*\n", b"", top + b"\r\n") + b"Connection: close" + gap + body if gap else head)
        pump(far.recv, self.wfile.write)
        far.close()

    def do_CONNECT(self):
        self.relay(self.path.lower(), b"")

    def do_GET(self):
        run = self.server.run
        if not self.path.startswith("/"):
            url = urlsplit(self.path)
            head = ["%s %s HTTP/1.1" % (self.command, (url.path or "/") + ("?" + url.query if url.query else ""))]
            head += ["%s: %s" % h for h in self.headers.items() if not re.match("proxy-|connection", h[0], re.I)]
            keep = "Upgrade" if "upgrade" in self.headers else "close"
            first = "\r\n".join(head + ["Connection: " + keep, "", ""]).encode("latin-1")
            return self.relay("%s:%s" % (url.hostname, url.port or 80), first)
        found = re.fullmatch(r"/(\w+)/(https?)/([\w.-]+?)(?::(\d+))?(/[^?#]*)?(\?.*)?", self.path, re.A)
        if not found or not hmac.compare_digest(found[1], run.token):
            self.close_connection = True
            return self.fail(403, "not a PROFILE_CHECK_URL address")
        port = "" if found[4] in (None, {"http": "80", "https": "443"}[found[2]]) else ":" + found[4]
        origin, path, raw = "%s://%s%s" % (found[2], found[3].lower(), port), found[5] or "/", self.body()
        with run.lock:
            run.touched = time.time() if self.command == "POST" else run.touched
            run.check_cloud_sign_in(self.command, origin, self.path.split("?")[0], found[6] or "", self.headers, raw)
            self.answer(*run.handle(self.command, origin, path, found[6] or "", self.headers, raw))

    do_POST = do_PUT = do_PATCH = do_DELETE = do_HEAD = do_OPTIONS = do_GET


class Run:
    """Runs the plan's commands behind the gate and records what each one sent."""

    def __init__(self, plan, hide_key, online=False, steps=None):
        new = lambda prefix: prefix + secrets.token_hex(11)
        self.plan, self.token, self.lock, self.touched, self.batches = plan, new(""), threading.Lock(), 0, {}
        self.ids, self.words = {"A": new("uprof_01"), "B": new("uprof_01")}, {"A": new("w"), "B": new("w")}
        self.stubs_allowed, self.cloud_key = False, new("AKIA")
        self.spoof, self.logs, self.left, self.job = new("uprof_01"), [], [], self.new_job(None, "setup")
        server = ThreadingHTTPServer(("127.0.0.1", 0), Gate)
        server.run, server.handle_error = self, self.crashed
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.address = "127.0.0.1:%d" % server.server_port
        self.env = {k: v for k, v in os.environ.items() if k.lower() not in ("all_proxy", "no_proxy")}
        for name in ("http_proxy", "https_proxy", "HTTP_PROXY", "HTTPS_PROXY"):
            self.env[name] = "http://" + self.address
        self.env.update(NO_PROXY=self.address, no_proxy=self.address, NODE_USE_ENV_PROXY="1",
                        PROFILE_CHECK_URL="http://%s/%s" % (self.address, self.token), PROFILE_CHECK_SPOOF=self.spoof)
        for name in "AB":
            self.env.update({"PROFILE_CHECK_ID_" + name: self.ids[name], "PROFILE_CHECK_WORD_" + name: self.words[name]})
        self.own_key, self.watch, self.read = "sk-ant-own-" + new(""), os.path.abspath(STATE), 0
        calls = [c for r in plan["rows"] for c in r["calls"]] + list(steps or [])
        files = {os.path.abspath(c.rsplit(":", 1)[0]): c.rsplit(":", 1)[0] for c in calls}
        spell = lambda hosts: ["%s:%d" % a for h in hosts for a in addresses(*h.rsplit(":", 1))]
        for host in plan["allow"]:
            if any(re.fullmatch(r"[\d.]+|.*:.*", a) and public(a) for a, _ in addresses(*host.rsplit(":", 1))):
                sys.exit(host + " is on the internet, and allow opens only local or private services")
        for name, text in (("sitecustomize.py", "import profile_check_watch\n"), ("profile_check_watch.py", WATCH_PY), ("watch.cjs", WATCH_JS), ("watch.log", ""), ("watch.json", json.dumps({
                "log": os.path.join(self.watch, "watch.log"), "claude": spell(plan["hosts"]), "allow": spell(plan["allow"]),
                "online": online, "files": files, "calls": calls, "trace": steps is not None}))):
            with open(os.path.join(STATE, name), "w", encoding="utf-8") as f:
                f.write(text)
        self.env.update(PROFILE_CHECK_WATCH=os.path.join(self.watch, "watch.json"), PROFILE_CHECK_OWN_KEY=self.own_key,
                        PROFILE_CHECK_CLOUD_KEY=self.cloud_key,
                        PYTHONPATH=os.pathsep.join([self.watch] + os.environ.get("PYTHONPATH", "").split(os.pathsep)).rstrip(os.pathsep),
                        NODE_OPTIONS='%s --require "%s"' % (os.environ.get("NODE_OPTIONS", ""),
                                                          os.path.join(self.watch, "watch.cjs").replace("\\", "/")))
        if online:  # an install goes out the way the machine normally does; the watch still logs it
            self.env.update({k: os.environ.get(k, "") for k in self.env if k.lower().endswith("_proxy")})
        if plan["key"] and os.environ.get(plan["key"]):
            SEEN_SECRETS.add(os.environ[plan["key"]])
        if plan["key"] and (hide_key or os.environ.get(plan["key"])):
            self.env[plan["key"]] = NO_KEY

    def watched(self):
        """Takes in what the watch logged since the last call. Returns the listed files entered and lines run."""
        with open(os.path.join(STATE, "watch.log"), encoding="utf-8") as f:
            seen = f.read().splitlines()
        new, self.read = {tuple(l.split(" ", 1)) for l in seen[self.read:]}, len(seen)
        self.started = any(k == "started" for k, _ in new)
        REACHED.update(scrub(v)[:80].replace("local:", "127.0.0.1:") for k, v in new if k == "reached")
        REACHED.discard(self.address)
        for host in (scrub(v)[:80] for k, v in new if k == "blocked"):
            BLOCKED.add(host)
            if host not in self.plan["ignore"]:
                self.job["problems"].add("tried to reach %s around the check" % host)
        return {v for k, v in new if k in ("ran", "entered")}

    def crashed(self, *args):
        if not isinstance(sys.exc_info()[1], OSError):
            self.job["problems"].add("the script couldn't answer a request (%s)" % sys.exc_info()[0].__name__)

    @staticmethod
    def new_job(row, case):
        return {"row": row, "case": case, "problems": set(), "count": 0, "others": 0, "bare": 0, "kinds": {}, "unsent": {}, "primary": None,
                "seen": set(), "create": None, "profile_requests": 0, "own": 0, "replies": iter(row.get("replies", []) if row else [])}

    def check_cloud_sign_in(self, method, origin, path, query, headers, raw):
        given = " ".join(headers.get(name, "") for name in ("authorization", "x-api-key", "api-key"))
        self.cloud = bool(CLOUD.search(origin) or "AWS4-" in given or self.cloud_key in given)
        if not self.cloud or self.own_key in given:
            return
        if self.cloud_key not in given:
            self.job["problems"].add("a cloud request used another credential: give the client PROFILE_CHECK_CLOUD_KEY")
        elif "AWS4-" in given and not signature_fits(self.cloud_key, method, path, query, headers, raw):
            self.job["problems"].add("a request changed after it was signed, so AWS would refuse it: add the ID before signing")

    def handle(self, method, origin, path, query, headers, raw):
        job, path = self.job, path.rstrip("/")
        for name in ("x-api-key", "authorization", "api-key"):
            SEEN_SECRETS.update(v.split()[-1] for v in headers.get_all(name, []) if len(v) > 7)
        try:
            body = json.loads(raw)
        except ValueError:
            body = None
        body = body if isinstance(body, dict) else {}
        request = {"origin": origin, "cloud": self.cloud, "path": path, "query": query, "headers": headers.items(), "raw": raw}
        batch = re.search(r"/messages/batches/([\w-]+)(/results|/cancel)?$", path)
        if batch and batch[1] in self.batches:
            made, results = self.batches[batch[1]]
            return (200, results, "application/x-jsonl") if batch[2] == "/results" else (200, made)
        job["profile_requests"] += "/user_profiles" in path
        if path.endswith("/user_profiles") and method == "POST":
            job["create"] = job["create"] or request
            if self.cloud and re.search(r"bedrock|aiplatform|azure", origin):
                job["problems"].add(origin + " has no profile endpoints: create profiles where the docs say for that platform")
            return 200, dict(body, id="uprof_01" + secrets.token_hex(11), type="user_profile")
        if "/user_profiles" in path:
            return 200, {"data": [], "next_page": None, "id": path.rsplit("/", 1)[1], "enforcement_status": "unrestricted"}
        if path.endswith("/oauth/token"):
            job["problems"].add("its sign-in needs renewing, which the check doesn't do: sign in again first")
            return 503, {"error": "temporarily_unavailable"}
        cloud = CLOUD_PATH.search(path)
        if method != "POST" or not (cloud or path.endswith(MODEL_PATHS)):
            if method == "POST":
                job["problems"].add("sent POST %s, which the check can't test" % scrub(origin + path)[:120])
            return 404, {"type": "error", "error": {"type": "not_found_error", "message": "profile_check"}}
        converse = cloud and cloud[2]
        if converse:
            if "user_profile_id" in body or HEADER in headers and "user_profile_id" not in from_converse(body):
                job["problems"].add("on Converse, user_profile_id goes only in additionalModelRequestFields")
            body = from_converse(body)
        shape = [body.get(k) for k in ("tool_choice", "output_config", "output_format", "response_format")]
        shape += sorted(str(t.get("function", t).get("name")) for t in body.get("tools") or [] if isinstance(t, dict))
        kind = scrub("%s%s %s%s" % (origin, path, body.get("model", ""), " stream" if body.get("stream") else ""))[:200]
        kind += " tools/format " + digest(shape)[:6] if any(shape) else ""
        other_vendor = bool(converse) and "." in cloud[1] and not re.search("(?i)anthropic|claude", cloud[1])
        words = self.inspect(job, headers, body, raw, (self.cloud and "bedrock" in origin) or bool(cloud and cloud[1]), other_vendor)
        if job["row"] and job["row"].get("fallback") and (job["primary"] or kind) == kind:
            job["primary"] = kind
            if converse:
                return 429, {"__type": "ThrottlingException", "message": "profile_check"}
            return 529, {"type": "error", "error": {"type": "overloaded_error", "message": "profile_check"}}
        if job["case"] == "refused" and self.ids["A"] in str(headers).split() + re.split(r"\W+", repr(raw)):
            if converse:
                return 400, {"__type": "ValidationException", "message": "profile_check"}
            return 400, {"type": "error", "error": {"type": "invalid_request_error", "message": "profile_check"}}
        if cloud or self.cloud:
            job["unsent"][unquote(kind)] = origin
        else:
            job["kinds"].setdefault(kind, request)
        text = " ".join(["ok"] + words)
        if path.endswith(("/count_tokens", "/count-tokens:rawPredict")):
            return 200, {"input_tokens": 1}
        if not path.endswith("/batches"):
            block = fake_block(body, next(job["replies"], None), text)
            kind, reply = converse_reply(path, block) if converse else fake_reply(path, body, block)
            return 200, reply, kind
        items, name = [i for i in body.get("requests") or [] if isinstance(i, dict)], "msgbatch_" + secrets.token_hex(8)
        now = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        made = {"id": name, "type": "message_batch", "processing_status": "ended", "created_at": now, "ended_at": now,
                "expires_at": now, "results_url": "%s/%s%s/%s/results" % (
                    self.env["PROFILE_CHECK_URL"], origin.replace("://", "/"), path, name),
                "request_counts": dict(processing=0, succeeded=len(items), errored=0, canceled=0, expired=0)}
        self.batches[name] = made, "".join(json.dumps({"custom_id": i.get("custom_id"), "result": {
            "type": "succeeded", "message": fake_message(i.get("params") or {}, fake_block(
                i.get("params") or {}, next(job["replies"], None), text))}}) + "\n" for i in items)
        return 200, made

    def inspect(self, job, headers, body, raw, bedrock=False, other_vendor=False):
        """Checks the ID on one model request. Returns the customers' words it holds."""
        row, problem = job["row"], job["problems"].add
        extra = body.get("extra_headers")
        carried = [v.strip() for v in headers.get_all(HEADER, [])]
        carried += [v for k, v in (extra.items() if isinstance(extra, dict) else []) if k.lower() == HEADER]
        if bedrock:
            if carried and "user_profile_id" not in body:
                problem("the ID went only in the header, which Amazon Bedrock doesn't read: put user_profile_id in the body")
            carried = [str(body["user_profile_id"])] if "user_profile_id" in body else []
        held = [name for name in "AB" if self.words[name].encode() in raw]
        job["count"] += 1
        if self.spoof.encode() in raw or any(self.spoof in v for v in headers.values()):
            problem("an ID sent by the caller left the application")
        params = [i.get("params") for i in body.get("requests") or [] if isinstance(i, dict)]
        if any(isinstance(p, dict) and "user_profile_id" in p for p in [body] * (not bedrock) + params):
            problem("sent user_profile_id in the body")
        own = any(self.own_key in v for v in headers.values())
        job["own"] += own
        job["bare"] += not carried and not own and not other_vendor
        job["others"] += other_vendor
        if other_vendor and carried:
            problem("an ID went to a model that isn't Claude")
        if own and carried:
            problem("an ID went out with a customer's own key")
        elif job["case"] == "own-key":
            pass
        elif row and row["status"] == "tagged" and job["case"] in ("normal", "refused"):
            mine = [name for name in "AB"[:row["customers"]] if carried == [self.ids[name]]]
            job["seen"].update(["id" + name for name in mine] + ["word" + name for name in held])
            if len(held) > 1:
                problem("one request held both customers' content")
            elif carried and (not mine or (held and held != mine)):
                problem("a request carried the wrong ID")
        elif row and carried:
            problem("a request carried an ID where none belongs")
        return [self.words[name] for name in held]

    def command(self, line, row, case):
        job = self.job = self.new_job(row, case)
        log = os.path.join(STATE, "%s-%s.log" % (self.plan["rows"].index(row) + 1 if row else 0, case))
        self.logs.append(log)
        code = shell(line, log, dict(self.env, PROFILE_CHECK_CASE=case))
        self.touched = ended = time.time()
        while time.time() - self.touched < QUIET and time.time() - ended < 30:
            time.sleep(0.05)
        if row and self.touched - ended > 25:
            job["problems"].add("requests kept coming after its command ended")
        job["code"], job["ran"] = code, self.watched()
        if code:
            last = " ".join((read_log(log).strip().splitlines() or ["no output"])[-1].split())[:70]
            job["problems"].add("its command exited %s: %s (%s)" % (code, last, log))
        return job

    def row(self, row, case):
        job = self.command(row["run"], row, case)
        count, problem = job["count"], job["problems"].add
        each = row["customers"] if row["status"] == "tagged" else 1
        if case == "normal" and count < len(row["calls"]) * each:
            problem("made %s, and the plan lists %s for %s" % (
                many(count, "request"), many(len(row["calls"]), "call"), many(each, "customer")))
        if case == "normal" and row["status"] == "tagged":
            for call in (c for c in row["calls"] if c.rsplit(":", 1)[0] in job["ran"] and c not in job["ran"]):
                problem("the listed call at %s never ran" % call)
            if job["bare"]:
                problem("%d of %d requests had no ID" % (job["bare"], count))
            elif count and not (job["own"] or job["problems"] or job["seen"] & {"idA", "idB"}):
                problem("no request went to a Claude model")
            if row.get("customers") == 2 and len(job["seen"]) < 4:
                problem("one customer's ID or word never appeared")
            if row.get("fallback") and not (job["kinds"] or job["unsent"]):
                problem("the fallback never ran")
        if case == "own-key" and not job["own"]:
            problem("the customer's own key never went out (skip this case if the row can't use one)")
        if case == "refused" and (job["bare"] or "idB" not in job["seen"]):
            problem("with customer A refused, a request had no ID or customer B's never went out")
        say("  %s [%s]: %s" % (row["entry"], case, "; ".join([many(count, "request")] + sorted(job["problems"]))))
        return job

    def __enter__(self):
        if self.plan["setup"]:
            try:
                problems = self.command(self.plan["setup"], None, "setup")["problems"]
            except BaseException:
                self.__exit__()
                raise
            if problems:
                self.__exit__()
                sys.exit("Setup failed, nothing sent: " + "; ".join(sorted(problems)))
        return self

    def __exit__(self, *error):
        if self.plan["teardown"]:
            self.left = ["teardown: " + p for p in self.command(self.plan["teardown"], None, "teardown")["problems"]]
            say("\n".join(self.left)) if self.left else None
        for log in self.logs:
            read_log(log)


def shell(line, log, env):
    child = subprocess.Popen(line, shell=True, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, start_new_session=True)

    def copy():
        with open(log, "w", encoding="utf-8", buffering=1) as out:
            for text in child.stdout:
                out.write(scrub(text.decode("utf-8", "replace")))

    writer = threading.Thread(target=copy, daemon=True)
    writer.start()
    try:
        code = child.wait(TIMEOUT)
        writer.join(1)  # a service the command started can keep its output open
        return code
    except BaseException as e:
        os.killpg(child.pid, signal.SIGKILL) if hasattr(os, "killpg") else child.kill()
        if not isinstance(e, subprocess.TimeoutExpired):
            raise
        return "on the %d-second limit" % TIMEOUT


def read_log(log):
    """Masks credentials first seen after a line was saved, and returns the output."""
    with open(log, "r+", encoding="utf-8", errors="replace") as f:
        text = scrub(f.read())
        f.seek(0)
        f.write(text)
        f.truncate()
    return text


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args):
        return None


def call(method, url, headers, data):
    """Sends one request. Returns its status (None if unknown), error type and JSON body."""
    direct = [urllib.request.ProxyHandler({})] if url.startswith("http:") else []
    merged = {}
    for name, value in headers:
        if name.lower() not in SKIP_HEADERS:
            merged[name.lower()] = ", ".join(filter(None, [merged.get(name.lower()), value]))
    try:
        try:
            reply = urllib.request.build_opener(NoRedirect, *direct).open(
                urllib.request.Request(url, data, merged, method=method), timeout=TIMEOUT)
        except urllib.error.HTTPError as e:
            reply = e
        with reply:
            status, stream = reply.code, "event-stream" in reply.headers.get("content-type", "")
            lines = iter(lambda: reply.readline(1 << 20), b"")
            text = next((l[5:] for l in lines if l.startswith(b"data:")), b"") if stream else reply.read(1 << 22)
    except (OSError, http.client.HTTPException, ValueError) as e:
        return None, type(getattr(e, "reason", e)).__name__, {}
    try:
        body = json.loads(text)
    except ValueError:
        body = None
    body = body if isinstance(body, dict) else {}
    error = body.get("error") if isinstance(body.get("error"), dict) else {}
    if error.get("message"):
        say("    %s said: %s" % (urlsplit(url).netloc, scrub(" ".join(str(error["message"]).split()))[:200]))
    if status < 300 and method == "POST" and (error or not body):
        return None, "error inside a %d" % status, {}
    name = error.get("type")
    return status, name if isinstance(name, str) and re.fullmatch(r"[a-z_]{1,40}", name) else "", body


def shown_name(name):
    """Escapes a file name with unprintable characters, which could rewrite what the terminal shows."""
    return name if name.isprintable() else ascii(name)[1:-1]


def changed(since):
    names = [n for n in project_files() if os.path.getmtime(n) >= since]
    return ", ".join(map(shown_name, names[:8])) or "files were removed"


def passed(plan, state, source, row):
    sent = state["sent"].get(row["entry"])
    return bool(sent and sent["stamp"] == stamp(plan, source, row) and not sent["problems"] and sent["profile"])


def dry(plan, state, args):
    profile, numbers = "--no-profile" not in args, [a for a in args if a != "--no-profile"]
    if not all(n.isdigit() and 0 < int(n) <= len(plan["rows"]) for n in numbers):
        sys.exit("dry takes row numbers, counted from 1")
    if profile and not plan["profile"]:
        sys.exit("plan.json has no profile command: add one, or use --no-profile")
    open(MARK, "a").close()
    started, source, state["armed"] = time.time(), source_hash(), None
    remember(plan, state)
    missing, cleared, steps, common = scan(plan)
    for name, tried in state["dry"].items():
        tried["unrun"] = [p for p in tried.get("unrun", []) if p in steps.get(name, [])]
    save(state)
    rows = ([plan["rows"][int(n) - 1] for n in numbers]
            or [r for r in plan["rows"] if not passed(plan, state, source, r)])
    rows, create = [r for r in rows if r["run"]], None
    say("Dry run: the script answers the requests that reach it and sends none. It looks up the plan's host names. It can't see a client that ignores "
        "both its URL and the proxy variables.")
    with Run(plan, True, steps={p for below in steps.values() for p in below if ".py:" in p}
             | {f["at"] for f in plan["flags"] if ".py:" in f["at"]}) as run:
        for row in rows:
            old = state["dry"].get(row["entry"])
            if old and old["stamp"] == stamp(plan, source, row) and not old["problems"]:
                continue
            cases = [c for c in CASES[:3 + plan["own_keys"]] if row["status"] == "tagged" and c not in row.get("skip", [])]
            cases += ["refused"] if row["status"] == "tagged" and row.get("customers") == 2 else []
            jobs = {"normal": run.row(row, "normal")}
            jobs.update((case, run.row(row, case)) for case in cases if not jobs["normal"]["code"])
            state["dry"][row["entry"]] = {
                "stamp": stamp(plan, source, row), "kinds": sorted(jobs["normal"]["kinds"]),
                "origins": sorted({k["origin"] for k in jobs["normal"]["kinds"].values()}), "unsent": jobs["normal"]["unsent"],
                "traced": [f["at"] for f in plan["flags"]], "ran": sorted(jobs["normal"]["ran"]), "unrun": [p for p in steps.get(row["entry"], [])
                                                                if ".py:" in p and p not in jobs["normal"]["ran"]], "own ran": sorted(jobs.get("own-key", {}).get("ran", [])), "bare": jobs["normal"]["bare"], "counts": {c: j["own"] if c == "own-key" else j["count"] - j["others"] * (c == "normal" and row["status"] == "tagged") for c, j in jobs.items()},
                "problems": [p if c == "normal" else c + ": " + p for c, j in jobs.items() for p in sorted(j["problems"])]}
            past, problems = state["history"][row["entry"]], state["dry"][row["entry"]]["problems"]
            past.update(tried=True, cases=sorted(set(past["cases"] + cases)), failed=problems[0][:100] if problems else (
                past["failed"] if any(c.startswith(row["entry"] + ": didn't pass at first (") for c in cuts(plan, state)) else ""))
            save(state)
        if plan["unknown"]:
            before = "".join(read_log(log) for log in run.logs[:1])
            job = run.command(plan["unknown"], None, "unknown")
            said = read_log(run.logs[-1]) + read_log(run.logs[0])[len(before):]
            found = re.search(r"(?i)untagged|unknown (call|cust)|no (customer|(stored |profile )?id)|without an? (profile|customer|id)", said)
            state["logged"] = source if job["bare"] and found else None
            say("  unknown: exit %s, %s with no ID, %s" % (job["code"], many(job["bare"], "request"),
                                                          "logged" if found else "no log line with the word untagged"))
        if profile:
            job = run.command(plan["profile"], None, "profile")
            if job["problems"] or not job["create"]:
                sys.exit("The profile command: " + ("; ".join(sorted(job["problems"])) or "sent no create request"))
            create = None if job["create"]["cloud"] else job["create"]["origin"]
    if source_hash() != source:
        sys.exit("Files changed during the run (%s). List untracked ones under scratch, restore tracked ones in teardown, "
                 "then run dry again." % changed(started))
    for host in map(urlsplit, {o for r in rows for tried in [state["dry"][r["entry"]]]
                               for o in tried["origins"] + list(tried.get("unsent", {}).values())} | {create or API} - {API}):
        port = host.port or {"http": 80, "https": 443}[host.scheme]
        if "%s:%d" % (host.hostname, port) not in plan["hosts"]:
            sys.exit("The application sends to %s:%d. Add it to hosts, and tell the user." % (host.hostname, port))
    ready = [r["entry"] for r in rows if r["status"] == "tagged" and state["dry"][r["entry"]]["kinds"]
             and not state["dry"][r["entry"]]["problems"]]
    for row in rows:
        if state["dry"][row["entry"]]["unrun"]:
            say("Calls below %s never ran. Give it replies and data that reach them: %s" % (
                row["entry"], "; ".join(by_file(state["dry"][row["entry"]]["unrun"]))[:600]))
        own = set(state["dry"][row["entry"]]["unrun"]) & set(state["dry"][row["entry"]].get("own ran", []))
        if own:
            say("These ran only in the own-key case. Where one is just the branch for a customer's own key, skip that line as customer's "
                "key, and the user is told: " + "; ".join(by_file(own)))
        if state["dry"][row["entry"]]["problems"]:
            say("Fix first, left out of the send: %s (%s)" % (row["entry"], "; ".join(state["dry"][row["entry"]]["problems"])))
        elif row["status"] == "tagged" and gaps(row):
            say("Can't count as checked until this is closed; ask the user for what it needs: %s (%s)" % (row["entry"], "; ".join(gaps(row))))
    leftovers = sum(len(run.get("profiles", [])) for run in state["runs"]) * bool(create)
    if missing:
        sys.exit("Not ready to send: %s in the code that the plan doesn't cover. Run profile_check.py calls to list them. "
                 "What you can't vouch for, skip as not checked: the user is told. A Claude SDK call needs its own file:line skip."
                 % many(len(missing), "place"))
    untried = [r["entry"] for r in plan["rows"] if r["status"] == "tagged" and not state["history"][r["entry"]]["tried"]]
    if untried:
        sys.exit("Not ready to send: give these a run command and try them first (one that can't be routed can then go back "
                 "to null, and the user is asked): " + "; ".join(untried))
    if not ready and not leftovers and any(
            state["dry"][r["entry"]].get("unsent") and not state["dry"][r["entry"]]["problems"] for r in rows):
        state["dry only"] = source
        sys.exit("Nothing to send: the rows that passed call only cloud platforms, and the check doesn't send those. If a row "
                 "failed above, fix it and run dry again. Otherwise run report.")
    if not ready and not leftovers:
        sys.exit("No row is ready to send: each failed above or has already passed. To repeat a passed row, name it: dry 1.")
    kinds = [k for name in ready for k in state["dry"][name]["kinds"]]
    hosts = sorted({o for name in ready for o in state["dry"][name]["origins"]} | ({create} if create else set()))
    for host in (urlsplit(h) for h in hosts if h != API):
        port = host.port or {"http": 80, "https": 443}[host.scheme]
        for entry in plan["allow"] + plan["ignore"]:
            # An ignored host is never looked up: it matches by name, or as this machine.
            named = entry in plan["allow"] or re.match(r"localhost:|[\d.]+:", entry)
            if (addresses(*entry.rsplit(":", 1)) if named else {(entry.lower().rsplit(":", 1)[0], port)}
                    if entry.endswith(":%d" % port) else set()) & addresses(host.hostname, port):
                sys.exit(entry + " receives Claude calls: take it out of allow and ignore")
    if not create and hosts != [API]:
        sys.exit("Without a test profile, only calls straight to %s can be checked." % API)
    total = 2 * len(kinds) + 2 * sum("/batches " in k for k in kinds) + (3 if create else 0) + 2 * leftovers
    state["armed"] = {"rows": ready, "left_out": left_out(plan, state, source, cleared, ready) + [
        "callers not followed: " + ", ".join(common[:12])] * bool(common), "leftovers": leftovers, "hosts": hosts, "total": total, "create": create,
                      "stamp": approval(plan, source)}
    save(state)
    with open(os.path.join(STATE, "left-out.txt"), "w", encoding="utf-8", newline="") as f:
        f.write(leaving(state["armed"]))
    say("\nShow the user this, word for word:\n  " + consent(plan, state["armed"]))
    say("Then run this once, alone. Claude Code asks the user to approve it, or says to give it to them:\n  python3 %s/profile_check.py send %s"
        % (DIR, " ".join(limits(plan, state["armed"]))))


def plain_ip(text):
    """An IPv4 address written as IPv6 is classed by its IPv4 part, which older Pythons don't do."""
    ip = ipaddress.ip_address(text.split("%")[0])
    nat64 = ip.version == 6 and ip in ipaddress.ip_network("64:ff9b::/96")
    return ipaddress.ip_address(int(ip) & 0xFFFFFFFF) if nat64 else getattr(ip, "ipv4_mapped", None) or ip


def public(text):
    return plain_ip(text).is_global


def plain_name(host):
    """A lookup leaves the machine, so a name that could carry data isn't looked up. Only AWS answers for its own long names."""
    return len(host) <= 100 and (scrub(host) == host or host.endswith((".amazonaws.com", ".api.aws")))


def looked_up(host):
    """Keeps a name's first answer, so that the address that was checked is the one connected to."""
    if host in FOUND or host == urlsplit(API).netloc or not plain_name(host):
        return FOUND.get(host, [])
    try:
        return FOUND.setdefault(host, [plain_ip(a[4][0]) for a in socket.getaddrinfo(host, None, type=socket.SOCK_STREAM)])
    except (OSError, UnicodeError):  # not kept: setup may start the service later
        return []


def addresses(host, port):
    """The (address, port) pairs of one service: its name, each IP it resolves to, and "local" for this machine."""
    return {(a, int(port)) for a in [host.lower().rstrip(".")] + ["local" if a.is_loopback or a.is_unspecified else str(a) for a in looked_up(host)]}


def leaving(armed):
    """The permission prompt counts these items by their leading dash."""
    return "LEFT OUT, and may go out with no ID or break:" + "".join(
        "\n  - " + " ".join(scrub(item, False).split()) for item in armed["left_out"])


def limits(plan, armed):
    also = ["--key", plan["key"]] * bool(plan["key"]) + ["--also", ",".join(plan["allow"])] * bool(plan["allow"])
    also += ["--leaving", hashlib.sha256(leaving(armed).encode()).hexdigest()[:16]] * bool(armed["left_out"])
    return ["--to", ",".join(armed["hosts"]), "--at-most", str(armed["total"])] + also


def consent(plan, armed):
    others = [h for h in armed["hosts"] if h != API]
    return ("This runs the commands in plan.json and sends at most %d requests to %s, with the key or sign-in the application loads%s. It %srepeats each kind of call "
            "from %s twice: with a bad ID, then with %s. Model calls that succeed are billed.%s%s%s%s" % (
                armed["total"], ", ".join(armed["hosts"]), " (%s, if set)" % plan["key"] if plan["key"] else "",
                "creates one test profile, sends a delete request for it afterwards, and " if armed["create"] else "",
                many(len(armed["rows"]), "entry point"),
                "that profile's (or none if the create is refused, and then nothing counts as checked)" if armed["create"] else "none, so nothing counts as checked",
                "".join(" %s is not api.anthropic.com and may retry beyond this count." % h for h in others),
                " The commands can also reach %s." % ", ".join(plan["allow"]) if plan["allow"] else "",
                " It first looks for test profiles an earlier run left and sends a delete request for each." if armed["leftovers"] else "",
                "\n  " + leaving(armed) if armed["left_out"] else ""))


def send(plan, state, args):
    armed, source = state["armed"], source_hash()
    if not armed or armed["stamp"] != approval(plan, source) or args != limits(plan, armed) \
            or not re.fullmatch(r"[\w.:/, -]+", " ".join(args), re.A):  # the user reads these hosts and limits
        sys.exit("Nothing sent: this doesn't match an unused dry run of these files. Run dry again.")
    if not APPROVED and (not sys.stdin.isatty() or "CLAUDE_CODE_CHILD_SESSION" in os.environ):
        sys.exit("Nothing sent: no person approved it. In Claude Code, load /claude-api user-profiles, then run this "
                 "command alone and as printed. Otherwise the user runs it in their own terminal, not with ! in Claude "
                 "Code. In a container, use docker exec -it, without -T.")
    runs = [plan["setup"], armed["create"] and plan["profile"]] + [r["run"] for r in plan["rows"] if r["entry"] in armed["rows"]] + [plan["teardown"]]
    shown = "".join("\n  $ " + run.encode("unicode_escape").decode() for run in runs if run)
    if not APPROVED and input("The commands:" + shown + "\n" + consent(plan, armed) + "\nType yes: ").strip() != "yes":
        sys.exit("Nothing sent. Tell Claude Code that you declined.")
    record = {"requests": [], "left": [], "stopped": "did not finish", "profile": False, "profiles": []}
    state["armed"] = None
    state["runs"].append(record)
    save(state)

    def request(label, method, origin, path, headers, data=None):
        # git doesn't track the saved state, so an edit there goes unseen. A host counts only if plan.json lists it too.
        to = urlsplit(origin)
        planned = origin == API or "%s:%d" % (to.hostname, to.port or {"http": 80, "https": 443}[to.scheme]) in plan["hosts"]
        found = looked_up(to.hostname) if to.scheme != "https" else None
        exposed = found is not None and (not found or any(a.is_global for a in found))
        if not planned or exposed or origin not in armed["hosts"] or len(record["requests"]) >= armed["total"]:
            sys.exit("Stopped: a request was outside what the user approved, or went to a public host without https")
        line = {"for": label, "host": origin, "to": scrub("%s %s%s" % (method, origin, path.split("?")[0]))[:200], "status": None}
        record["requests"].append(line)
        save(state)
        headers = [(h, v.replace(NO_KEY, os.environ.get(plan["key"], NO_KEY).strip())) for h, v in headers]
        line["status"], line["error"], body = call(method, origin + path, headers, data)
        save(state)
        say("  %(for)s: %(to)s -> %(status)s %(error)s" % line)
        request.body = body
        return line["status"] or 0, an_id(body.get("id"))

    def an_id(value):
        return value if isinstance(value, str) and re.fullmatch(r"[\w-]{1,80}", value, re.A) else None

    def clean_up(old, entry):
        """Deletes a test profile that an earlier run may have left."""
        at = create["origin"], create["path"]
        if re.fullmatch(r"profile-check-[0-9a-f]{12}", entry[1]) and entry[0] == "".join(at) and request("earlier test profile, list", "GET", at[0], at[1] + "?limit=100", create["headers"])[0] == 200:
            page = request.body
            found = [an_id(p.get("id")) for p in page.get("data") or [] if isinstance(p, dict)
                     and (p.get("external_user_details") or {}).get("reference_id") == entry[1]]
            if (request("earlier test profile, delete", "DELETE", at[0], "%s/%s" % (at[1], found[0]), create["headers"])[0]
                    // 100 == 2 if found and found[0] else not page.get("next_page")):
                old["profiles"].remove(entry)

    def pair(name, kind, app, profile):
        """Sends the application's request with a bad ID, then with the control. Returns a problem or None."""
        codes, in_header = [], any(h.lower() == HEADER for h, _ in app["headers"])
        if not profile and (not in_header or app["origin"] != (armed["create"] or API)):
            return "no test profile, so a gateway can't be checked"
        for label, value in (("bad ID", BAD_ID), ("control", profile)):
            headers = [(h, value if h.lower() == HEADER else v) for h, v in app["headers"]]
            headers, raw = [h for h in headers if h[1] is not None], app["raw"]
            for made_up in run.ids.values():
                raw = raw.replace(made_up.encode(), (value or "").encode())
            batch = app["path"].endswith("/batches")
            record["left"] += ["a batch for %s may still be running" % name] if batch else []
            code, made = request("%s, %s" % (name, label), "POST", app["origin"], app["path"] + app["query"], headers, raw)
            codes.append(code)
            if batch and (code // 100 == 4 or (made and request(
                    name + ", cancel", "POST", app["origin"], "%s/%s/cancel" % (app["path"], made), headers, b"")[0] // 100 == 2)):
                record["left"].pop()
            if code != 400 and code // 100 != 2:
                break
        if codes[0] == 400 and codes[-1] // 100 == 2:
            return None
        return "%s: %s%s" % (kind, " then ".join(str(c or "no status") for c in codes),
                             " (the bad ID was accepted, so the ID is dropped on the way)" if codes[0] // 100 == 2 else "")

    with Run(plan, False, steps=[]) as run:
        jobs = {r["entry"]: run.row(r, "normal") for r in plan["rows"] if r["entry"] in armed["rows"]}
        create = armed["create"] and run.command(plan["profile"], None, "profile")["create"]
    for row in plan["rows"]:
        job = jobs.get(row["entry"])
        if job:
            if sorted(job["kinds"]) != state["dry"][row["entry"]]["kinds"]:
                job["problems"].add("made other kinds of request than in the dry run")
            job["result"] = {"stamp": stamp(plan, source, row), "count": job["count"] - job["others"], "kinds": len(job["kinds"]),
                             "problems": sorted(job["problems"])}
            state["sent"].pop(row["entry"], None)
            state["sent"].update({row["entry"]: job["result"]} if job["problems"] else {})
    profile = None
    try:
        if armed["create"]:
            if not create:
                record["stopped"] = "stopped: the profile command sent no create request"
                sys.exit(record["stopped"])
            body, reference = json.loads(create["raw"] or "{}"), "profile-check-" + secrets.token_hex(6)
            body["external_user_details"] = dict(body.get("external_user_details") or {}, reference_id=reference)
            for old, entry in [(r, e) for r in state["runs"] for e in r.get("profiles", [])][:armed["leftovers"]]:
                clean_up(old, entry)
            record["profiles"] = [[create["origin"] + create["path"], reference]]
            code, profile = request("test profile, create", "POST", create["origin"], create["path"],
                                    create["headers"], json.dumps(body).encode())
            if not profile and 400 <= code < 500:
                record["profiles"] = []
            save(state)
            if not profile and code not in (401, 403, 404):
                record["stopped"] = "stopped: creating the test profile returned %s" % (code or "no status")
                sys.exit(record["stopped"])
            if not profile:  # a token without the scope gets a 401; a dead one also fails every request below
                say("  %s Going on without a test profile, so nothing will count as checked." % (
                    "No profile endpoint answered there." if code == 404 else "This credential can't create profiles: it lacks the "
                    "role or scope, or if the requests below fail too, it has expired."))
        record["profile"] = bool(profile)
        for name, job in jobs.items():
            if not job["problems"]:
                found = [pair(name, kind, app, profile) for kind, app in job["kinds"].items()]
                state["sent"][name] = dict(job["result"], problems=[p for p in found if p], profile=bool(profile))
                save(state)
        record["stopped"] = ""
    finally:
        for _ in range(2 if profile else 0):
            code = request("test profile, delete", "DELETE", create["origin"], "%s/%s" % (create["path"], profile),
                           create["headers"])[0]
            if code // 100 == 2 or code == 404:
                record["profiles"] = []
                break
        record["left"] += run.left
        save(state)
        say("".join("Left behind: %s\n" % item for item in left_behind(state))
            + "This approval is used. Send again only if the user asks, after a new dry run."
            + " Tell Claude Code that this finished." * (not APPROVED))
    results = {r["entry"]: verdict(plan, state, source, r) for r in plan["rows"] if r["status"] == "tagged"}
    say("\n".join("%s: %s" % (name, text) for name, (_, text) in results.items()))
    sys.exit(1 if any(group in ("failed", "untagged", "no real ID") for group, _ in results.values()) else 0)


def left_behind(state):
    return [item for run in state["runs"] for item in run["left"]] + [
        "a test profile may exist at %s (reference_id %s); a send with a test profile looks for it among the newest 100" % tuple(entry)
        for run in state["runs"] for entry in run.get("profiles", [])]


def offline(run, line, log):
    # Tests start stub servers on this machine. They are reached directly unless a Claude host is here too.
    here = any(a == "local" for h in run.plan["hosts"] for a, _ in addresses(*h.rsplit(":", 1)))
    direct = run.address if here else "localhost,127.0.0.1"
    run.stubs_allowed = True
    code = shell(line, log, dict(run.env, NO_PROXY=direct, no_proxy=direct))
    run.stubs_allowed = False
    run.watched()
    return code, read_log(log)


def run_one(plan, state, args):
    online = args[:1] == ["--install"]
    words = args[online:][args[online:][:1] == ["--"]:] or sys.exit("run needs a command")
    line = words[0] if len(words) == 1 else shlex.join(words)
    if online and not INSTALL.fullmatch(line):
        sys.exit("--install takes one package install command")
    if unwatched(line):
        sys.exit(UNWATCHED_HELP)
    run, log = Run(plan, True, online), os.path.join(STATE, "run.log")
    code, text = (shell(line, log, run.env), read_log(log), run.watched())[:2] if online else offline(run, line, log)
    state["ran"] = state.get("ran", 0) + run.started
    state["unwatched"] = state.get("unwatched", []) + [" ".join(re.sub(r"^(cd \S+ && |\w+=\S* )*", "", scrub(line)).split()[:2])[-40:]] * (not run.started)
    text += "" if run.started else ("\nNot watched: no Python or Node process loaded the watch. If this ran in a container, "
                                    "start profile_check.py inside it.")
    say("(The start is cut. The whole output is in %s)\n" % log * (len(text) > 20000) + text[-20000:] + "".join("\nBlocked: " + host for host in sorted(BLOCKED)))
    sys.exit(code)


def check(plan, state, args):
    started, source, saved = time.time(), source_hash(), state["before" if args == ["--before"] else "checks"]
    run = Run(plan, True)

    def record(name, code, text, requests=None):
        saved[name] = {"run": plan["checks"][name], "code": code, "source": source, "requests": requests,
                       "watched": run.started, "fails": re.findall(r"\d+ (?:fail|error)", text, re.I)[-2:]}
        save(state)
        say("%s: exit %s\n%s" % (name, code, text[-1500:]))

    for name in (n for n in CHECKS[:3] if plan["checks"][n]):
        record(name, *offline(run, plan["checks"][name], os.path.join(STATE, name + ".log")))
    if any(plan["checks"][n] for n in CHECKS[3:]) and args != ["--before"]:
        with run:
            for name in (n for n in CHECKS[3:] if plan["checks"][n]):
                job = run.command(plan["checks"][name], None, "script")
                record(name, job["code"] or len(job["problems"]), read_log(run.logs[-1]) + "; ".join(job["problems"]),
                       job["profile_requests"])
    if source_hash() != source:
        sys.exit("Files changed during the run (%s), so these results count as out of date. List untracked ones under "
                 "scratch; a check must leave tracked ones as they were." % changed(started))
    sys.exit(1 if any(done["code"] for done in saved.values() if done["source"] == source) else 0)


def verdict(plan, state, source, row):
    now, tried, sent = stamp(plan, source, row), state["dry"].get(row["entry"]), state["sent"].get(row["entry"])
    tried = tried if tried and tried["stamp"] == now else None
    if row["status"] != "tagged":
        found = "; ".join(tried["problems"]) or "dry run: no ID sent" if tried else "not run"
        return "wrong" if tried and tried["problems"] else row["status"], "%s (%s)" % (row["reason"], found)
    if not tried:
        return "not run", "not run" + (" since the files changed" if row["run"] and row["entry"] in state["dry"] else "")
    if tried["problems"]:
        return "untagged" if tried["bare"] else "failed", "dry run: " + "; ".join(tried["problems"])
    if not sent or sent["stamp"] != now:
        return "dry", ("not sent" if tried["kinds"] else "not sent (cloud platform)") + "; in the dry run %s had the ID%s" % (many(tried["counts"]["normal"], "request"), (
            ", and %s below it never ran" % many(len(tried["unrun"]), "call")) * bool(tried.get("unrun")))
    if sent["problems"]:
        return "failed", "failed: " + "; ".join(sent["problems"])
    text = "%s for %s left the application with the ID; on %s, %s refused a bad ID and accepted %s" % (
        many(sent["count"], "request"), many(row["customers"], "customer"), many(sent["kinds"], "request type"),
        ", ".join(tried["origins"]), "the test profile's ID" if sent["profile"] else "the same request with no ID")
    short = gaps(row) + ["%s below it never ran" % many(len(tried["unrun"]), "call")] * bool(tried.get("unrun")) + ["a release is needed"] * any(
        f["kind"] == "release needed" and (".py:" not in f["at"] or f["at"].rsplit(":", 1)[0] in tried.get("ran", [])
                                           or f["at"] not in tried.get("traced", [])) for f in plan["flags"]) + ["%s not seen to run" % c for c in row["calls"] if ".py:" in c and c not in tried.get("ran", [c])] + ["batch results not read"] * any("/batches " in k for k in tried["kinds"])
    short += ["cloud requests not sent"] * bool(tried.get("unsent"))
    if not sent["profile"]:
        return "no real ID", "no real ID tried%s: %s" % ("".join("; " + gap for gap in short), text)
    return ("partial", "not as in production (%s): %s" % ("; ".join(short), text)) if short else ("proven", "checked: " + text)


def sources():
    for name in project_files():
        if (re.search(r"\.(py|[mc]?[jt]sx?|go|java|kt|rb|php|cs|rs|sh|ipynb)$", name) and os.path.getsize(name) < 1 << 20 and
                not re.search(r"(^|/)(tests?|__tests__|specs?|docs?|examples?|build|dist|%s)/|[._]test\.|(^|/)test_" % DIR, name)):
            with open(name, encoding="utf-8", errors="replace") as f:
                yield shown_name(name), f.read()


def skipped(plan, name):
    """The reason a file, or a folder that holds it, is skipped."""
    return next((k["reason"] for k in plan["skips"]
                 if (os.path.normpath(name) + os.sep).startswith(os.path.normpath(k["at"]) + os.sep)), "")


def code_lines(name, text):
    """Yields (number, line, whether it starts a definition, the enclosing definitions as (indent, name, line))."""
    # A string over several lines holds examples, and its indentation means nothing. Comments, quotes and
    # regexes are matched too, so that a backtick inside one opens nothing.
    strings = r'"""[\s\S]*?"""|\'\'\'[\s\S]*?\'\'\'' if name.endswith(".py") else (
        r"""//.*|/\*[\s\S]*?\*/|'(?:\\.|[^'\\\n])*'|"(?:\\.|[^"\\\n])*"|(?:[(,=:!&|?;{]|return) ?/(?:\\.|[^/*\\\n])+/|`(?:\\[\s\S]|[^`\\])*`""")
    text = re.sub(strings, lambda found: '""' + "\n" * found[0].count("\n") + " " * 99 if "\n" in found[0] else found[0], text)
    around = []
    for number, line in enumerate(text.splitlines(), 1):
        code, defined = line.strip(), DEFINES.search(line)
        if not code or re.match(r"#|//|/?\*|import\b|from \S+ import|export \{|[\w, ]+,?$|[)}\]][^(]*$", code):
            continue
        indent = len(line) - len(line.lstrip())
        around = [a for a in around if a[0] < indent]
        if defined:
            around.append((indent, next(g for g in defined.groups() if g), number))
        yield number, line, defined, list(around)


def scan(plan):
    """Follows Claude calls up through their callers, by name. Returns what the plan leaves out:
    missing (blocks the send), cleared (by a file or folder skip), steps (below each tagged row), names not followed."""
    texts = {os.path.normpath(name): text for name, text in sources() if len(text) < 500 * (text.count("\n") + 9)}  # not minified
    callers, defined = collections.defaultdict(set), collections.Counter()
    for name, text in texts.items():
        for word in set(re.findall(r"(\w{3,})\s*(?:<[^()\n]*>)?\(", text)):
            callers[word].add(name)
        defined.update(set(re.findall(r"\b(?:def|function\*?|func(?: \([^)]*\))?|fn|const|let|var|async)\s+(\w{3,})", text)))
    parsed = functools.lru_cache(None)(lambda name: list(code_lines(name, texts[name])))
    holder = lambda name, around: (name, around[0][1] if around else "the module")
    sites, up, egress, clients, todo = collections.defaultdict(list), collections.defaultdict(set), set(), {}, []
    direct, common, depth, via = set(), set(), collections.defaultdict(int), collections.defaultdict(set)

    def add(function, place):
        todo.extend([] if function in sites else [function])
        sites[function] += [] if place in sites[function] else [place]

    @functools.lru_cache(None)
    def uses(function, named):
        call = re.compile(r"(?<!\w)%s\s*((<[^()]*>)?\(%s)" % (function, "|[,)]" * named))
        return [("%s:%d" % (other, number), holder(other, around))
                for other in (texts if named else callers[function]) if function in texts[other] and call.search(texts[other])
                for number, line, starts, around in parsed(other)
                if function in line and call.search(line) and not (starts and around[-1][1] == function)]

    for name, text in texts.items():
        lines = parsed(name) if any(re.search(p, text) for p in (CALL, CLIENT, PAYLOAD)) else []
        senders = {holder(name, around) for _, line, starts, around in lines if around and not starts and SENDS.search(line)}
        for number, line, starts, around in lines:
            place = "%s:%d" % (name, number)
            if re.search(CALL, line[starts.end():] if starts else line) or (PAYLOAD.search(line) and (
                    holder(name, around) in senders or re.search(r"model|max_tokens", line))):
                add(holder(name, around), place)
                found = re.search(CALL, line)
                direct.update([name] * bool(found) + [holder(name, around)] * bool(found and found[0].endswith("(")))
            egress.update([place] if EGRESS.search(line) else [])
            clients.update({place: holder(name, around)} if CLIENT.search(line) else {})
    while todo:
        name, function = called = todo.pop(0)
        named = function in plan["wrappers"]
        if not named and (depth[called] > 6 or defined[function] > (2 if len(function) > 5 else 1) or (
                (len(callers[function]) > 19 or len(function) < 6) and called not in direct)):  # too common a name to follow
            common.update([called] if callers[function] - {name} else [])
        else:
            for place, caller in uses(function, named):
                if caller != called:
                    up[called].add(caller)
                    via[called, caller].add(place)
                    depth.setdefault(caller, depth[called] + 1)
                    add(caller, place)
    where = {place: function for function, places in sites.items() for place in places}
    listed = {os.path.normpath(c): r["status"] for r in plan["rows"] for c in r["calls"]}
    lines = {os.path.normpath(k["at"]) for k in plan["skips"] if ":" in k["at"]}
    below = {}  # what a row's function calls is below that row; a tagged row counts first
    for tagged in (True, False):
        more = {where[p] for p, status in listed.items() if p in where and (status == "tagged") == tagged}
        while more:
            below.update({f: tagged for f in more if f not in below})
            more = {f for f in sites if f not in below and up[f] & more}
    rows = {where[place] for place in listed if place in where}
    placed = set(listed) | lines
    open_places = [(p, f) for f, places in sites.items() for p in places if p not in placed and (
        f in rows or (p in egress and f not in below)
        or (not up[f] and p == places[0] and f not in below and not placed.intersection(places)))]
    open_places += [(p, f) for p, f in clients.items() if p not in placed and not any(b[0] == f[0] for b in below)]
    # Only "not checked" covers, by folder, a file that calls a model itself. A Claude SDK call needs a line skip.
    files = {os.path.normpath(k["at"]) for k in plan["skips"]}
    clear = lambda p, f: (skipped(plan, f[0]) and p not in egress and f not in rows and (
        f[0] in files or f[0] not in direct or skipped(plan, f[0]) == "not checked"))
    cleared = collections.Counter(f[0] if f[0] in direct else os.path.dirname(f[0]) + "/" for p, f in open_places if clear(p, f))
    missing = sorted({"%s in %s" % (p, f[1]) for p, f in open_places if not clear(p, f)})
    steps = {}
    for row in (r for r in plan["rows"] if r["status"] == "tagged"):
        under, more = set(), {where[p] for p in map(os.path.normpath, row["calls"]) if p in where}
        # A top-level table's other lines are the work of other rows, which are driven or named as untagged.
        others = {os.path.normpath(c) for r in plan["rows"] if r["status"] == "tagged" or goes_untagged(r) for c in r["calls"]}
        others -= set(map(os.path.normpath, row["calls"]))
        while more:
            under |= more
            more = {f for f in sites if f not in under and any(g[1] != "the module" or via[f, g] - others for g in up[f] & more)}
        steps[row["entry"]] = sorted(p for f in under for p in sites[f] if p not in placed and not skipped(plan, f[0]))
    return missing, cleared, steps, sorted({f[1] for f in common if not skipped(plan, f[0])})


def list_calls(plan, state, args):
    missing, cleared, _, common = scan(plan)
    found = [place for place in missing if place.startswith(tuple(args) or "")]
    for depth in range(99, len(os.path.commonpath(found or ["."]).split("/")) * bool(args), -1):  # folded into folders
        folded = collections.Counter("/".join(place.split("/")[:depth]) for place in found)
        if len(folded) <= 40:
            break
    say("\n".join(name if name in found else "%s/ (%d)" % (name, count) for name, count in sorted(folded.items()))
        or "Nothing left to place. Skips of whole files or folders cleared %d, which the user will be asked about."
        % sum(cleared.values()))
    if len(folded) < len(found):
        with open(os.path.join(STATE, "calls.txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(found))
        say("The whole list is in %s/calls.txt: search it there." % STATE)
    if common:
        say("Callers not followed, because the name is common. Put only the few that lead to Claude in wrappers: " + ", ".join(common))


def tagged_calls(plan):
    places = {c for r in plan["rows"] if r["status"] == "tagged" for c in r["calls"]}
    return collections.Counter(c.rsplit(":", 1)[0] for c in places)


def remember(plan, state):
    """Keeps the most that each row ever claimed, so that a later cut can't pass unseen."""
    for row in plan["rows"]:
        past = state["history"].setdefault(row["entry"], {"files": {}, "cases": [], "tagged": False, "entry": False,
                                                          "tried": False, "failed": ""})
        for name, count in collections.Counter(c.rsplit(":", 1)[0] for c in row["calls"]).items():
            past["files"][name] = max(count, past["files"].get(name, 0))
        past["most"] = max(len(row["calls"]), past.get("most", 0))  # a corrected line in another file is no cut
        past["tagged"] |= row["status"] == "tagged"
        past["blocker"] = past.get("blocker", False) or goes_untagged(row)
        past["entry"] |= bool(row["run"]) and row["starts_at"] == "entry"
    state["wrappers"] = sorted(set(state["wrappers"] + plan["wrappers"]))
    state["files"].update({name: max(count, state["files"].get(name, 0)) for name, count in tagged_calls(plan).items()})


def cuts(plan, state):
    rows, found = {row["entry"]: row for row in plan["rows"]}, []
    now = tagged_calls(plan)
    for name, past in state["history"].items():
        row = rows.get(name)
        cut = ["removed"] if not row else ["no longer tagged"] if row["status"] != "tagged" else (
            ["fewer calls in " + f for f, count in past["files"].items() if now[f] < state["files"].get(f, 0)
             and sum(c.startswith(f + ":") for c in row["calls"]) < count and len(row["calls"]) < past.get("most", 0)]
            + ["no longer tries " + PLAIN[c] for c in past["cases"] if c in row.get("skip", []) or (
                c == "refused" and row.get("customers") != 2) or (c == "own-key" and not plan["own_keys"])]
            + ["no longer starts at the entry"] * (past["entry"] and row.get("starts_at") != "entry"))
        if past["tagged"] and cut:
            found.append("%s: %sClaude narrowed its check (%s)" % (name, "didn't pass at first (%s), then " % past["failed"] if past["failed"] else "", ", ".join(cut)))
        elif past.get("blocker") and ids_needed(plan) and not (row and (row["status"] == "tagged" or goes_untagged(row))):
            found.append("%s: went out with no ID, now %s" % (name, "marked " + row["reason"] if row else "removed"))
    found += ["%s was removed from the plan's wrappers, so calls through it may be unchecked" % name for name in state["wrappers"] if name not in plan["wrappers"]]
    found += ["the answer on %s changed to no" % what for key, what in ANSWERS if key in state.get("yes", []) and plan[key] is False]
    return found + ["the record of earlier runs was deleted, so earlier cuts can't be shown"] * state["reset"]


def left_out(plan, state, source, cleared, ready):
    """What the check won't cover, in the script's words. The user is asked about it before a send."""
    found = cuts(plan, state)
    for row in sorted((r for r in plan["rows"] if r["status"] == "tagged"),
                      key=lambda r: not state["dry"].get(r["entry"], {}).get("unrun")):
        group, text = verdict(plan, state, source, row)
        unsent = group in ("dry", "no real ID") and row["entry"] not in ready
        why = [text] if unsent or group in ("not run", "failed", "untagged") else gaps(row)
        unrun = state["dry"].get(row["entry"], {}).get("unrun", [])
        why += ["calls below it never ran: " + "; ".join(by_file(unrun))] * bool(unrun and group == "dry")
        why += ["not tried: " + ", ".join(PLAIN[c] for c in row.get("skip", []))] * bool(row.get("skip"))
        found += ["%s: %s" % (row["entry"], "; ".join(why))] if why else []
    found += ["no log line seen for a call with no customer"] * (state.get("logged") != source)
    for name in (n for n in CHECKS[3:] if plan["shipped"][n]):
        done = state["checks"].get(name)
        done = done if done and done["source"] == source and done["run"] == plan["checks"][name] else None
        found += ["%s command: %s" % (name, "failed" if done else "not run")] * (not done or bool(done["code"]))
    found += ["%s: %s (%s)" % (r["entry"], PLAIN[r["status"]], r["reason"]) for r in plan["rows"] if r["status"] != "tagged"]
    for reason in sorted({k["reason"] for k in plan["skips"] if ":" in k["at"]}):
        found.append("skipped as %s: %s" % (reason, ", ".join(k["at"] for k in plan["skips"] if ":" in k["at"] and k["reason"] == reason)))
    return found + ["%d places skipped by file or folder: %s" % (
        sum(cleared.values()), ", ".join("%s (%d)" % pair for pair in cleared.most_common(12)))] * bool(cleared)


def by_file(places):
    grouped = collections.defaultdict(list)
    for place in places:
        grouped[place.rsplit(":", 1)[0]].append(place.rsplit(":", 1)[1])
    return ["%s:%s" % (name, ",".join(sorted(lines, key=int))) for name, lines in grouped.items()]


def ids_needed(plan):
    return any(plan[key] is not False for key, _ in ANSWERS)


def goes_untagged(row):
    """A row that sends a customer's call to Claude with no ID, on purpose."""
    return row["status"] in ("untagged", "no-path") or (row["status"] != "tagged" and row["reason"] not in NO_ID_NEEDED)


def blockers_of(plan, rows, unseen):
    """Customer calls that carry no ID, or that the check didn't show to carry one."""
    return [("Goes out with no ID", ["%s (%s)" % (row["entry"], row.get("reason") or "seen in the dry run")
                                     for row, group, _ in rows if group == "untagged" or goes_untagged(row)]
             + ["%s (%s)" % (k["at"], k["reason"]) for k in plan["skips"] if k["reason"] in REASONS and k["reason"] not in NO_ID_NEEDED]),
            ("Failed the check", [row["entry"] for row, group, _ in rows if group in ("failed", "wrong")]),
            ("Tagged, but not checked as in production", ["%s (%s)" % (row["entry"], UNPROVEN[group]) for row, group, _ in rows
                                                          if row["status"] == "tagged" and group in UNPROVEN]),
            ("Cut, skipped or not covered by the check", unseen + [k["at"] for k in plan["skips"] if k["reason"] == "not checked"]),
            ("Can go out with no ID in any project", [
                "calls with no known customer", "customers with no profile yet (not backfilled, creation failed, or suspended)",
                "every call while %s is off" % plan["setting"]])]


def report(plan, state, args):
    if not (state["runs"] or state["armed"] or state.get("dry only") == source_hash() or args == ["--unchecked"]):
        sys.exit("No dry run has reached the send. Start the script where the application runs and drive the rows. If you "
                 "can't, tell the user what stops you and ask how to go on; only on their word, run report --unchecked.")
    source = source_hash()
    rows = [(row,) + verdict(plan, state, source, row) for row in plan["rows"]]
    named = lambda *groups: [row["entry"] for row, group, _ in rows if group in groups]
    few = lambda names: "; ".join(names[:4]) + (" and %d more" % (len(names) - 4) if len(names) > 4 else "")
    tagged = [(row, state["dry"][row["entry"]] if group != "not run" else None)
              for row, group, _ in rows if row["status"] == "tagged"]
    untried = lambda case: sum(not tried or tried["counts"].get(case, -1) < (case != "suspended") or bool(gaps(row))
                               for row, tried in tagged)
    reached = {p for _, tried in tagged if tried for p in tried.get("ran", [])}
    (missing, cleared, steps, common), requests = scan(plan), [r for run in state["runs"] for r in run["requests"]]
    flags = ["%s at %s (%s)" % (flag["kind"], flag["at"], flag["what"]) for kind in KINDS for flag in plan["flags"] if flag["kind"] == kind]
    look = [("Cut from the check by Claude", [cut + ", and what is left passed" * (cut.split(": ")[0] in named("proven")) for cut in cuts(plan, state)]),
            ("May go out with no ID or break: never run, or not sent", named("not run", "dry")),
            ("May go out with no ID: %d places Claude skipped by file or folder. Largest" % sum(cleared.values()),
             ["%s (%d)" % pair for pair in cleared.most_common(8)]),
            ("Customer calls the plan lists as going out with no ID", named("untagged")), ("No way to tag", named("no-path")),
            ("Left untagged on purpose, Claude's call", named("dont-touch")),
            ("Failed the check", named("failed", "wrong")),
            ("A bad ID was refused, but no real ID was tried", named("no real ID")),
            ("Accepted by the API check, but not run the way production runs them", named("partial")),
            ("Not tried with a customer's own key", [row["entry"] for row, tried in tagged if plan["own_keys"] and (
                not tried or not tried["counts"].get("own-key") or gaps(row))]),
            ("No ID in the dry run for Claude's made-up suspended or excluded customer",
             [row["entry"] for row, tried in tagged if tried and tried["counts"].get("suspended")]),
            ("Replaced or different in the check",
             list(dict.fromkeys([g for row, _ in tagged for g in gaps(row)] + ["stub at " + p for p in plan["stubs"]]))),
            ("Functions whose callers the scan couldn't follow", common),
            ("Files with calls below a tagged row not seen to run (only Python is traced)", by_file(sorted({p for below in steps.values() for p in below} - reached))),
            ("Calls in the code that the plan doesn't cover", missing),
            ("Calls Claude skipped", ["%s (%s)" % (k["at"], k["reason"]) for k in sorted(plan["skips"], key=lambda k: k["reason"] not in (
                "not checked", "unused", "not a Claude call"))])]
    narrowed = ["%s (passed after Claude narrowed its check)" % cut.split(": ")[0] if cut.split(": ")[0] in named("proven") else cut for cut in look[0][1]]
    gaps_found = blockers_of(plan, rows, narrowed + missing + ["callers of " + name for name in common] + [
        "not seen to run: " + place for place in look[-3][1]] + ["%d places skipped by file or folder" % sum(cleared.values())] * bool(cleared) + [
        "%s not tried on %s" % (PLAIN[case], many(n, "entry point")) for case, n in sorted(collections.Counter(
            case for row, _ in tagged for case in row.get("skip", [])).items())] + [
        "no log line seen for a call with no customer"] * (state.get("logged") != source))
    zdr, told = plan["offers_zdr"] is not False, lambda key: "You said " if plan[key] else "It isn't known whether "
    why = [told("offers_zdr") + "you offer zero data retention (ZDR) to your customers. This check doesn't cover ZDR. The docs ask for the ID on "
           "each request for a customer you offer it to. Steps to offer ZDR: " + (plan["zdr_page"] or DOCS + "/user-profiles/check-eligibility")] * zdr
    why += ["It isn't known whether profiles are required for your customers."] * (plan["required"] is None)
    why += ["Claude recorded that you don't offer zero data retention to your customers and that profiles aren't required. "
            "If that's wrong, say so."] * (not ids_needed(plan))
    why += ["Claude couldn't read these docs pages, so check its work against them: " + ", ".join(plan["unread_docs"])] * bool(plan["unread_docs"])
    lines = ["Check these yourself (Claude wrote the list of entry points and the driver):"]
    lines += ["- %s (%d): %s" % (title, len(names), few(names) if title.startswith(("No ID in", "Replaced", "Calls Claude")) else
                                 "; ".join(names[:25]) + " and %d more in the report" % (len(names) - 25) * (len(names) > 25))
              for title, names in look if names]
    lines += ["- Flagged by Claude, in its words (%d): %s" % (len(flags), "; ".join(flags))] if flags else []
    if any(map(untried, CASES[:3])):
        lines += ["- Cases Claude skipped: " + "; ".join("%s on %d" % (PLAIN[case], n) for case, n in sorted(collections.Counter(
            case for row, _ in tagged for case in row.get("skip", [])).items()))] * any(r.get("skip") for r, _ in tagged)
        lines.append("- Not tried as in production, of %d rows meant to be tagged: %s" % (len(tagged), "; ".join(
            "%s on %d" % (what, untried(case)) for case, what in zip(CASES, [
                "a caller's ID in the header", "in the body", "a suspended or excluded customer"]))))
    hosts = sorted({o for name in named("proven") for o in state["dry"][name]["origins"]})
    worked = "What worked: the API refused a bad ID and accepted a real one. " * bool(hosts) + ("ID checked as in production on %d of %d customer entry points Claude listed%s%s." % (
        len(named("proven")), len(tagged) + sum(r["status"] == "untagged" for r in plan["rows"]),
        ", only on the calls each run reached: " + "; ".join("%s (%s)" % (name, many(
            state["sent"][name]["kinds"], "request type")) for name in named("proven"))
        if hosts else "",
        ", at %s%s" % (", ".join(hosts), "" if hosts == [API] else " (not only api.anthropic.com)" if API in hosts
                       else " (not api.anthropic.com)") if hosts else "")
        + " Another %d passed, but not fully as in production." % len(named("partial")) * bool(named("partial")))
    failures = ["run %d %s" % (n, run["stopped"]) for n, run in enumerate(state["runs"], 1) if run["stopped"]]
    failures += ["run %d, %s: %s" % (n, r["for"], r["status"] or "no answer")
                 for n, run in enumerate(state["runs"], 1) if not run["stopped"] for r in run["requests"]
                 if (r["status"] != 400 if r["for"].endswith("bad ID") else (r["status"] or 0) // 100 != 2)]
    left = left_behind(state)
    sent = ("Approved requests: %d answered%s, in %s%s.%s%s" % (
        sum(bool(r["status"]) for r in requests), "".join(
            " by " + ", ".join(sorted(h)) for h in [{r["host"] for r in requests if r["status"]}] if h),
        many(len(state["runs"]), "run"),
        ", some with no test profile" if any(not run["profile"] and not run["stopped"] for run in state["runs"]) else "",
        " Failed: %s." % few(failures) if failures else "", " Left behind: %s." % "; ".join(left) if left else ""))
    stood_in = sorted({o for tried in state["dry"].values() for o in tried["origins"] + list(tried.get("unsent", {}).values())})
    lines.append("Hosts tried: blocked %s; not blocked %s; answered by the script %s. Watched: dry runs, sends, checks and "
                 "%s started with run. Started with run but not watched: %s. Not seen: other commands, temporary ports on this machine, and "
                 "programs that ignore the proxy, unless they are Python or Node and keep PYTHONPATH and NODE_OPTIONS." % (tuple(
                     ", ".join(h) or "none" for h in (state.get("blocked", []), sorted(set(state.get("reached", []) + plan["allow"])), stood_in))
                     + (many(state.get("ran", 0), "command"), "%d (%s), whose hosts may be missing here; installs go straight to the network" % (
                         len(state["unwatched"]), "; ".join(sorted(set(state["unwatched"])))) if state.get("unwatched") else "none")))
    checks, todo = [], named("wrong", "failed") + [r["entry"] for r, g, _ in rows if g == "untagged" != r["status"]]
    todo += named("dry", "not run", "no real ID") + [r["entry"] for r, g, text in rows if g == "partial" and "(batch results not read)" not in text]
    for name, line in plan["checks"].items():
        done, before = state["checks"].get(name), state["before"].get(name)
        done = done if done and done["run"] == line and done["source"] == source else None
        same = done and before and done["fails"] and before["source"] != source and all(done[k] == before[k] for k in ("run", "code", "fails"))
        todo += ["the %s check" % name] if (line or name == "tests") and not (done and (not done["code"] or same)) else []
        checks.append((name, scrub(line or ""), "not run" if not done else "%s%s%s%s%s%s" % (
            ("failed, exit %s" if done["code"] and name in CHECKS[3:] else "exit %s") % done["code"], "" if done.get("watched") else ", hosts not watched", ", as before the changes" if done["code"] and same else "",
            ", command changed since the baseline" if before and before["run"] != line else "",
            ", " + many(done["requests"], "profile request") + " answered by the script" * bool(done["requests"])
            + ", so not exercised" * (
                name == "erasure" and not done["requests"]) if done.get("requests") is not None else "",
            ", through Claude's own wrapper" if re.search(r"(^|&& |\b(sh|bash|node|tsx|python\S*)( -\S+)* )[^\s=]*%s/" % DIR, line) else "")))
    lines.append("The scan can miss calls made by name at run time. The application's log of calls with no customer is the "
                 "backstop: %s." % ("seen in the dry run" if state.get("logged") == source else "NOT seen in the dry run"))
    setting = plan["setting"] + "".join(" (set %s first)" % ", ".join(n) for n in [plan["needs"]] if n)
    ran = {name: result for name, _, result in checks}
    ship = lambda name: "%s (%s)" % (scrub(plan["shipped"][name] or "no command built"), ran.get(name, "not run").split(",")[0])
    when = DOCS + "/user-profiles/how-user-profiles-work#when-to-use-it"
    steps = ["Have an engineer review the diff%s." % (", starting with what failed or isn't checked yet: " + few(todo) if todo else "")] + [
             "If Anthropic hasn't told you that you need profiles, the docs say to ask your account team or, if you don't have one, "
             "Anthropic support: " + when] * (not plan["required"]) + [
             "If your end users can't direct or prompt the model, the docs say to ask your account team before you create any profiles: " + when
             ] * (plan.get("users_prompt") is not True) + [
             "Migrate, then deploy, and release anything listed above as release needed. Migrate command: " + ship("migrate"),
             "Repeat this check in a fresh copy of the code for each environment, with its key and host, on a throwaway database: python3 %s/profile_check.py dry, "
             "then the send command it prints." % DIR,
             "Exclude tenants that aren't customers, then see who would get a profile: " + ship("backfill dry run"),
             "Before a bulk backfill, the docs say to contact your account team, who can raise the rate limit on creating profiles.",
             "Turn on %s. Until then nothing is tagged and the backfill creates no profiles. To roll back, turn it off." % setting,
             "Backfill a few customers by adding the command's limit option, confirm their calls succeed, then run it for the rest: " + ship("backfill"),
             "Watch your logs for untagged calls, and check live traffic as the docs describe: "
             "%s/user-profiles/attribute-requests#check-your-traffic" % DOCS,
             "For each cloud account or other organization that will send IDs, do the link or sharing setup the docs ask for, then "
             "add it to the setting that lets it send IDs: %s/user-profiles/platforms" % DOCS]
    later = ["If a customer uses an Anthropic program through you, see the docs on enrollment links, which this change doesn't build: "
             "%s/user-profiles" % DOCS, "Erasure command, to be given its arguments (check that it covers a customer who stays): " + ship("erasure")]
    short = [worked if requests else "Nothing was sent, so no ID was checked at the API."] + [sent] * bool(state["runs"])
    short += ["Not sent yet: python3 %s/profile_check.py send %s" % (DIR, " ".join(limits(plan, state["armed"])))] if state["armed"] else []
    short += ["Checks (exit 0 means the command succeeded): %s." % "; ".join("%s %s" % (name, result) for name, _, result in checks)]
    short += ["Tagging not done: you said profiles are required for your customers. The docs say to send the ID on every request for a customer, "
              "so these are blockers until each call is shown to send it:" if plan["required"] else "Still without an ID, or not fully checked:"]
    short += ["- %s (%d): %s" % (title, len(names), "; ".join(names[:8]) + " and %d more in the report" % (len(names) - 8) * (len(names) > 8))
              for title, names in gaps_found if names]
    asks = [text for text in flags if not text.startswith("rollout step")]
    short += ["- For you to fix or decide, in Claude's words (%d): %s" % (len(asks), "; ".join(asks))] * bool(asks)
    short += ["Not listed, because Claude marked them so: your own use, other providers, customers' own keys, unused code and code "
              "that doesn't call Claude."] + why
    short += ["How to turn it on:"] + ["%d. %s" % pair for pair in enumerate(steps, 1)]
    notes = [text for text in flags if text not in asks]
    short += ["Claude's own rollout notes, which the order above overrides: " + "; ".join(notes)] * bool(notes) + ["Every call, request and host is in " + REPORT]
    short = [scrub(line, False) for line in short]
    lines = [scrub(line, False) for line in lines]  # long file names in the plan stay readable
    cell = lambda text: html.escape(scrub(str(text), False))
    table = lambda data: "<table>%s</table>" % "".join(
        "<tr>%s</tr>" % "".join("<td>%s</td>" % cell(c) for c in line) for line in data)
    page = ['<!doctype html><meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="default-src '
            "'none'; style-src 'unsafe-inline'\"><title>User profiles</title><style>body{font:15px/1.5 system-ui;"
            "margin:2em auto;max-width:70em;padding:0 1em}td{border-top:1px solid #ccc;padding:.4em;vertical-align:top}"
            "tr:first-child{font-weight:600}</style><h1>User profiles</h1>"]
    page += ["<div>%s</div>" % cell(line) for line in short] + ["<h2>Details</h2>"] + ["<div>%s</div>" % cell(line) for line in lines]
    page += ["<h2>Entry points</h2>", table([("Entry point", "Calls Claude listed", "Status", "Result", "Request types seen", "Command")] + [
        (row["entry"], ", ".join(row["calls"]), "not run" if group == "not run" else "partly run" if "below it never ran" in text else row["status"], text,
         "" if group == "not run" else "; ".join(state["dry"].get(row["entry"], {}).get("kinds", []) + sorted(state["dry"].get(row["entry"], {}).get("unsent", {}))),
         scrub(row["run"] or "")) for row, group, text in rows])]
    page += ["<h2>Requests sent</h2>", table([("Run", "For", "Request", "Status")] + [
        (n, r["for"], r["to"], "%s %s" % (r["status"] or "no status", r.get("error", "")))
        for n, run in enumerate(state["runs"], 1) for r in run["requests"]])]
    page += ["<h2>Checks</h2>", table([("Check", "Command", "Result")] + checks)]
    for title, items in (*[(title, names) for title, names in gaps_found if names], ("Flagged by Claude", flags), look[0], *look[7:9], *look[-4:],
                         ("Places skipped by file or folder", ["%s (%d)" % pair for pair in cleared.most_common()]),
                         ("Replaced or overridden by the driver", plan["stubs"]),
                         ("Untracked paths not watched for changes", plan["scratch"]), ("Also", later)):
        page += ["<h2>%s</h2><ol>" % title] + ["<li>%s</li>" % cell(item) for item in items] + ["</ol>"]
    with open(REPORT, "w", encoding="utf-8") as f:
        f.write("\n".join(page))
    say("\n".join(line if re.match(r"-|\d+\. ", line) or not number else "\n" + line for number, line in enumerate(short)))


def main(args):
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(errors="backslashreplace")
    commands = {"calls": list_calls, "run": run_one, "check": check, "dry": dry, "send": send, "report": report}
    if not args or args[0] not in commands:
        sys.exit(__doc__)
    for name in {"SIGTERM", "SIGHUP", "SIGINT"} & set(dir(signal)):
        if signal.getsignal(getattr(signal, name)) != signal.SIG_IGN:  # nohup keeps the run going
            signal.signal(getattr(signal, name), lambda *_: sys.exit("Stopped"))
    inside = [os.path.join(STATE, name) for name in (os.listdir(STATE) if os.path.isdir(STATE) else [])]
    for path in [DIR, STATE, MARK, REPORT] + inside:
        if os.path.islink(path):
            sys.exit(path + " is a link, and the script writes there. Remove it.")
    plan, state = load_plan(), load_state()
    state["yes"] = sorted(set(state.get("yes", [])) | {key for key, _ in ANSWERS if plan[key] is not False})
    try:
        commands[args[0]](plan, state, args[1:])
    finally:
        save(state)


if __name__ == "__main__":
    main(sys.argv[1:])
