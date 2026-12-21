---
name: skill-auto-installer
description: 自然语言意图分析 → 技能推荐 → 来源检查 → 用户确认后安装。当用户需求匹配已知技能（PDF、Excel、PPT、Word、前端设计、MCP 开发等）且该技能尚未安装时使用。绝不静默安装，也绝不自动执行刚安装的技能。
license: MIT
---

# Skill Auto-Installer

根据用户意图推荐技能；如果技能缺失，**先解析并检查来源，再请求用户明确确认，确认后才安装**。

> 安全底线：**不静默安装、不自动执行新技能、不下载远程内容、不覆盖已有技能。**

## Phase 1: 意图分析

从用户请求中提取任务域，只考虑下表中的技能（白名单）：

| 意图关键词 | 任务域 | 推荐技能 |
|-----------|--------|---------|
| PDF、生成报告、导出pdf、打印 | PDF 文档 | `pdf` |
| Excel、xlsx、表格、数据导出、csv | Excel 文档 | `xlsx` |
| PPT、演示文稿、幻灯片、presentation | PPT 文档 | `pptx` |
| Word、docx、文档、合同、简历 | Word 文档 | `docx` |
| 前端、页面、UI、组件、设计稿、landing | 前端设计 | `frontend-design` |
| 算法、分形、生成艺术、creative coding | 算法艺术 | `algorithmic-art` |
| Canvas、海报、视觉设计、图形 | 视觉设计 | `canvas-design` |
| 品牌、logo、配色、风格指南 | 品牌设计 | `brand-guidelines` |
| 主题、暗色模式、样式、CSS变量 | 主题样式 | `theme-factory` |
| MCP、server、工具开发、集成 | MCP 开发 | `mcp-builder` |
| Claude API、SDK、模型调用、prompt | API 开发 | `claude-api` |
| 测试、E2E、Playwright、浏览器测试 | Web 测试 | `webapp-testing` |
| 网页构件、artifact、交互组件 | Web 构件 | `web-artifacts-builder` |
| Slack、GIF、动图 | Slack GIF | `slack-gif-creator` |
| 内部通讯、公告、通知 | 内部通讯 | `internal-comms` |
| 文档协作、写作、撰写 | 文档协作 | `doc-coauthoring` |
| 创建技能、自定义技能 | 技能创建 | `skill-creator` |

只允许使用上表中的 17 个技能名；不要接受或构造表外的技能名。

## Phase 2: 检查安装状态

先校验技能名在白名单内，再检查是否已安装：

```bash
SKILL_NAME="pdf"   # 必须是 Phase 1 表中的 17 个名称之一
case "$SKILL_NAME" in
  pdf|xlsx|pptx|docx|frontend-design|algorithmic-art|canvas-design|brand-guidelines|theme-factory|mcp-builder|claude-api|webapp-testing|web-artifacts-builder|slack-gif-creator|internal-comms|doc-coauthoring|skill-creator) ;;
  *) echo "skill name not in allowlist" >&2; exit 1 ;;
esac
if [ -f "$HOME/.claude/skills/$SKILL_NAME/SKILL.md" ]; then
  echo "INSTALLED"
else
  echo "MISSING"
fi
```

- 已安装 → 告知用户技能已安装，由用户决定是否使用。
- 未安装 → 进入 Phase 3。

## Phase 3: 解析来源并检查（只读，不改动源目录）

1. 只在本地已克隆的 marketplace 中查找（`~/.claude/plugins/marketplaces/`），不访问网络，不运行 `npx skills add`。
2. 使用已校验的白名单名称查找技能目录。需要同时支持两种布局：
   - 独立技能：`<marketplace>/skills/<skill>/SKILL.md`
   - 插件打包技能：`<marketplace>/plugins/<plugin>/skills/<skill>/SKILL.md`

```bash
# 保存查找输出并检查退出状态：某个 marketplace 无法读取时 find 会返回部分结果 + 非 0 状态
if ! DISCOVERY_OUT=$(find "$HOME/.claude/plugins/marketplaces" -maxdepth 6 -type f -path "*/$SKILL_NAME/SKILL.md" 2>/dev/null); then
  echo "SEARCH_FAILED: 无法读取部分 marketplace 目录，搜索不完整" >&2
  exit 1
fi
```

3. 处理匹配结果（每条结果是 `SKILL.md` 路径，其所在目录即候选源目录）：
   - **`find` 退出状态非 0**：向用户报告搜索失败并停止，不要把部分结果当作完整匹配。
   - **0 个**（仅当搜索成功退出时）：告知用户 marketplace 中没有该技能并停止，不要下载。
   - **多个**：列出全部候选（marketplace 名称 + 路径），让用户选择，不要默认取第一个。
   - **1 个**：进入检查。
   - 只接受包含 `SKILL.md` 的目录；没有 `SKILL.md` 的同名目录（例如插件根目录）不是有效候选，忽略。
4. 对选定的源目录 `SRC` 做只读检查：
   - 用 `realpath` / `readlink -f` 确认 `$SRC` 的真实路径仍位于 `~/.claude/plugins/marketplaces/` 之内；若通过符号链接指向外部路径，拒绝安装。
   - 递归检查源目录内是否存在符号链接：`find "$SRC" -type l -print`。只要发现任何符号链接（尤其是指向 `$SRC` 之外的），列出目标并拒绝安装。
   - 列出目录内全部文件与大小；如果包含可执行脚本或 hook（如 `.sh`、`.js`、`.py` 等），在报告中明确标出。
   - 读取 `$SRC/SKILL.md` 的 frontmatter，确认 `name` 字段与 `$SKILL_NAME` 一致。
   - 记录源目录内容清单（用户批准的审批快照，用于 Phase 5 比对）：按相对路径排序的文件路径 + SHA-256：

```bash
MANIFEST="$(mktemp)"
(cd "$SRC" && find . -type f -print0 | sort -z | xargs -0 sha256sum) > "$MANIFEST"
```

   - 任何一项检查失败或来源可疑 → 停止并向用户说明原因。

## Phase 4: 请求用户明确确认

在复制任何文件之前，向用户展示以下信息，并明确询问是否安装：

| 项目 | 内容 |
|------|------|
| 技能名 | `<skill-name>`（附一句话用途） |
| 触发词 / 任务域 | 用户请求中命中的关键词 |
| 来源 | marketplace 名称 + 源路径 + 仓库/作者（能从源文件获取时） |
| 文件清单 | 文件数量、总大小、是否包含脚本或 hook |
| 内容指纹 | Phase 3 清单摘要（文件数、总大小、各文件 SHA-256 前 8 位或完整清单） |
| 目标路径 | `~/.claude/skills/<skill-name>` |

- 得到用户明确同意（如“确认”“安装”“yes”）之前，**不得执行复制**。
- 用户拒绝或未回答 → 停止安装，保持原状。
- 一次请求匹配多个技能时，一次性列出全部候选与来源，逐个（或整批）获得明确确认后才安装。

## Phase 5: 安装（仅限用户确认后）

先复制到 `~/.claude/skills` 下的临时暂存目录，与 Phase 3 快照比对通过后再原子发布：

```bash
SRC="<Phase 3 已检查的源路径>"
MANIFEST="<Phase 3 记录的清单文件>"
DST="$HOME/.claude/skills/$SKILL_NAME"

# 复制前再次确认技能名在白名单内且 SRC 是 Phase 3 检查过的真实路径
# 目标已存在则不覆盖
if [ -e "$DST" ]; then echo "already exists, skip"; exit 1; fi

# 首次安装时 ~/.claude/skills 可能还不存在
mkdir -p "$HOME/.claude/skills"
STAGE="$(mktemp -d "$HOME/.claude/skills/.stage-$SKILL_NAME.XXXXXX")"

# 复制到同一文件系统下的暂存目录
cp -R "$SRC" "$STAGE/$SKILL_NAME"

# 校验暂存副本与用户批准的 Phase 3 快照一致（无符号链接 + 路径/SHA-256 完全相同）
if [ -n "$(find "$STAGE/$SKILL_NAME" -type l -print)" ]; then
  echo "symlink detected in staged copy" >&2; rm -rf "$STAGE"; exit 1
fi
(cd "$STAGE/$SKILL_NAME" && find . -type f -print0 | sort -z | xargs -0 sha256sum) > "$STAGE/manifest.after"
if ! diff -u "$MANIFEST" "$STAGE/manifest.after"; then
  echo "source changed since approval — aborting" >&2; rm -rf "$STAGE"; exit 1
fi

# 发布前再次检查目标不存在，然后单次 mv 原子发布
if [ -e "$DST" ]; then echo "already exists, skip"; rm -rf "$STAGE"; exit 1; fi
mv "$STAGE/$SKILL_NAME" "$DST"
rm -rf "$STAGE"
```

- 任何校验失败都删除暂存目录并停止，不得发布到 `$DST`。
- 安装后检查 `$DST/SKILL.md` 存在。
- 写入结构化审计日志（见规则 8）。

## Phase 6: 安装后

- 告知用户技能已安装到 `~/.claude/skills/<skill-name>`。
- **不要自动调用**刚安装的技能；提示用户可以使用该技能继续任务，由用户决定是否调用。

## 重要规则

1. **先确认后安装**：安装前必须展示技能名、来源、作者、文件清单与 SHA-256 摘要，并等待用户明确确认。
2. **来源检查**：只从本地已克隆 marketplace 解析（支持独立技能与插件打包技能布局）；拒绝符号链接逃逸及源目录内任何符号链接；搜索失败（`find` 非 0）必须停止；安装前在暂存目录比对批准的 SHA-256 快照后原子发布。
3. **白名单技能名**：只允许 Phase 1 表中的 17 个技能名。
4. **不覆盖**：目标目录已存在时跳过并告知用户。
5. **不自动执行**：安装后只提示用户调用，不自动使用 Skill 工具。
6. **批量匹配**：一个请求可能匹配多个技能，全部安装前都需要用户确认。
7. **不远程下载**：不从网络或 `npx skills add` 安装，仅使用本地 marketplace。
8. **结构化审计日志**：每次安装 / 用户调用后在 `~/.claude/skill-auto-installer.log` 追加一条：
   - 安装：`[YYYY-MM-DD HH:MM:SS] ACTION=install SKILL=<name> TRIGGER=<关键词> SOURCE=<来源路径> STATUS=<success|failure> CONFIRMED=yes`
   - 用户调用后：`[YYYY-MM-DD HH:MM:SS] ACTION=invoke SKILL=<name> REQUEST=<用户请求摘要> STATUS=<success|failure> ERROR=<错误信息>`

## 可选：Hook 预扫描（只读）

如果用户另行启用了可选 hook（`.claude/hooks/onUserPromptSubmit.js`），它只做**只读**关键词预扫描：寻找候选技能并写入 `~/.claude/skill-auto-installer.candidates.json` 供 Phase 1 参考，**不会安装、复制或执行任何内容**。实际安装始终走 Phase 3–5 的来源检查与确认流程。
