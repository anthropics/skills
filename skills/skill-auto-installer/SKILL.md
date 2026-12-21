---
name: skill-auto-installer
description: 自然语言意图分析 → 技能推荐 → 来源检查 → 用户确认后安装。当用户需求匹配已知技能（PDF、Excel、PPT、Word、前端设计、MCP 开发等）且该技能尚未安装时使用。绝不静默安装，也绝不自动执行刚安装的技能。
license: MIT
---

# Skill Auto-Installer

根据用户意图推荐技能；如果技能缺失，用本技能目录下的 `scripts/install.js` 完成只读检查、用户确认与安全安装。该脚本统一处理白名单校验、marketplace 搜索、只读快照、SHA-256 + 权限模式清单、暂存校验与原子目录发布。

> `SKILL_DIR` 必须是**本 `SKILL.md` 所在目录的绝对路径**（不是用户的项目目录）。例如安装到 `~/.claude/skills/skill-auto-installer/` 时：
> `SKILL_DIR="$HOME/.claude/skills/skill-auto-installer"`。每次命令都可能在**全新的 shell** 中运行，因此下面每个代码块都会先重新设置 `SKILL_DIR`（不要依赖上一次命令的环境变量）；请把示例路径替换为实际技能目录的绝对路径。

> 安全底线：**不静默安装、不自动执行新技能、不下载远程内容、不覆盖已有技能、不修改 marketplace。**

## Phase 1: 意图分析

从用户请求中提取任务域，只考虑下表中的 17 个技能（白名单）：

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

## Phase 2: 检查与解析

运行：

```bash
# 每个新 shell 都先设置 SKILL_DIR（本 SKILL.md 所在目录的绝对路径）
SKILL_DIR="<本 SKILL.md 所在目录的绝对路径，例如 $HOME/.claude/skills/skill-auto-installer>"
node "$SKILL_DIR/scripts/install.js" inspect <skill-name>
```

脚本输出 JSON，按 `status` 分支处理：

- `installed`：技能已安装，告知用户，由用户决定是否使用。
- `not_found`：marketplace 中没有该技能，停止，不要下载。
- `blocked_existing`：目标目录存在但不是可识别的已安装技能，告知用户并停止，不要删除或覆盖它。
- `multiple`：把 `candidates` 列表（marketplace + 路径）展示给用户选择，然后用 `--source "<路径>"` 重新运行 `inspect`。
- `ready`：把输出中的 `snapshotDir`、`manifestDigest`、`fileCount`、`totalBytes`、`flaggedFiles` 用于 Phase 3 展示与确认。
- 退出码非 0 / `status: "error"`：把 `code` 和 `message` 告诉用户并停止（例如 `SEARCH_FAILED`、`NON_REGULAR_ENTRY`、`NAME_MISMATCH`）。

脚本只在 `~/.claude/plugins/marketplaces/` 中搜索（支持独立技能与插件打包布局），只接受白名单技能名；搜索失败会直接报错，不会返回部分结果。

## Phase 3: 请求用户明确确认

在运行 `publish` 之前，把以下信息展示给用户并询问是否安装：

| 项目 | 内容 |
|------|------|
| 技能名 | `<skill-name>`（附一句话用途） |
| 触发词 / 任务域 | 用户请求中命中的关键词 |
| 来源 | 输出中的 `marketplace` + `source` |
| 文件清单 | `fileCount` 个文件、`totalBytes` 字节；`flaggedFiles`（含脚本或 hook） |
| 内容指纹 | `manifestDigest`（权限规范化后的 SHA-256 + 权限模式清单摘要） |
| 目标路径 | `~/.claude/skills/<skill-name>` |

- 得到用户明确同意（如“确认”“安装”“yes”）之前，**不得运行 `publish`**。
- 用户拒绝或未回答：运行 `SKILL_DIR="<本 SKILL.md 所在目录的绝对路径>"; node "$SKILL_DIR/scripts/install.js" discard "<snapshotDir>"` 清理临时快照并停止。
- 一个请求匹配多个技能时，对每个技能分别 `inspect` → 确认 → `publish`。

## Phase 4: 安装（仅限用户确认后）

运行（可把用户请求中的触发词放进 `--trigger`）：

```bash
# 新 shell 中重新设置 SKILL_DIR
SKILL_DIR="<本 SKILL.md 所在目录的绝对路径，例如 $HOME/.claude/skills/skill-auto-installer>"
node "$SKILL_DIR/scripts/install.js" publish <skill-name> "<snapshotDir>" --trigger "<触发关键词>"
```

脚本会：

1. 复核快照未被修改（重新扫描并比对 SHA-256 + 权限模式清单）；
2. 按批准清单在 `~/.claude/skills/.stage-<name>-XXXXXX` 生成暂存副本并再次比对；
3. 以**原子目录重命名**发布到 `~/.claude/skills/<skill-name>`（目标已存在时拒绝，不覆盖、不嵌套）；
4. 成功后删除暂存目录与快照，并写入审计日志 `~/.claude/skill-auto-installer.log`。

输出 `status: "success"` 后确认 `~/.claude/skills/<skill-name>/SKILL.md` 存在。

## Phase 5: 安装后

- 告知用户技能已安装到 `~/.claude/skills/<skill-name>`。
- **不要自动调用**刚安装的技能；提示用户可以使用该技能继续任务，由用户决定是否调用。

## 重要规则

1. **先确认后安装**：安装前必须展示技能名、来源、文件清单与 `manifestDigest`，等待用户明确确认。
2. **来源检查**：只用本地已克隆 marketplace；脚本拒绝符号链接、FIFO 等非常规文件与名称不一致的 `SKILL.md`，搜索失败直接报错。
3. **白名单技能名**：只允许 Phase 1 表中的 17 个名称。
4. **不覆盖**：目标已存在时脚本拒绝。
5. **不自动执行**：安装后只提示用户调用。
6. **批量匹配**：多个技能需分别确认、分别安装。
7. **不远程下载**：不从网络或 `npx skills add` 安装。
8. **结构化审计日志**：`publish` 成功后写入 `~/.claude/skill-auto-installer.log`，格式：`[YYYY-MM-DD HH:MM:SS] ACTION=install SKILL=<name> TRIGGER=<关键词> SOURCE=<来源路径> STATUS=success CONFIRMED=yes`。

## 可选：Hook 预扫描（只读）

如果用户另行启用了可选 hook（`.claude/hooks/onUserPromptSubmit.js`），它只做只读关键词预扫描并写入 `~/.claude/skill-auto-installer.candidates.json`，不会安装、复制或执行任何内容。实际安装始终走本技能的 `inspect` → 确认 → `publish` 流程。
