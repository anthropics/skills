---
name: ui-theme
description: Visual theme and UI/UX rules for dashboards, admin consoles, settings screens, login pages and internal tools. Warm-neutral surfaces, one crimson accent with a gradient, an always-dark sidebar, light and dark modes, and ready-made component patterns (app shell, cards, KPIs, forms, toggles, tabs, modals, save bar, toasts, empty states). Use when building or restyling any such UI, or when asked to match this theme.
---

# UI theme

A dense, calm operator console. Small type (13.5px base), warm off-white ground, white cards with hairline borders, one saturated crimson accent used sparingly, and color reserved for meaning. The sidebar stays dark in both modes. Motion is quick and springy, never decorative for its own sake.

## Principles

1. **One accent.** Crimson marks the current item, the primary action, focus and selection. Don't use it for decoration or for status.
2. **Color means state.** `ok` green, `warn` amber, `halt` red, `live` violet (in progress, running, changed). Every status color comes as a triad: solid text, a soft `-wash` fill and a `-line` border.
3. **Warm neutrals.** Grays lean slightly pink-warm. Never pure `#000`/`#fff` grays for text; use `--ink` … `--faint`.
4. **Hairlines over shadows.** Separate things with 1px `--line` borders. Shadows are for things that float (menus, modals, toasts, hover lift).
5. **Dense but breathable.** 13–14px text, 8–20px internal padding, 14–16px gaps between blocks.
6. **Monospace for machine values.** IDs, keys, slugs, codes, durations and numbers in tables use `--mono` with tabular figures.
7. **Every state is designed:** hover, active (1px press), focus ring, disabled (45% opacity), loading (skeleton), empty, error, dirty/unsaved.

## Setup

```html
<link rel="preconnect" href="https://fonts.googleapis.com" />
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin />
<link href="https://fonts.googleapis.com/css2?family=Inter:wght@400..800&family=Poppins:wght@500;600;700;800&family=JetBrains+Mono:wght@400;500;600&display=swap" rel="stylesheet" />
<meta name="color-scheme" content="light dark" />
```

Load Inter as a variable font (`400..800`) so the 650 and 750 weights render. If the product needs a non-Latin script, add a matching Noto Sans family after the first font in `--display` and `--body`.

Theme is set with `data-theme="light|dark"` on `<html>`.

## Tokens

```css
:root {
  color-scheme: light;

  --ground: #f7f4f5;
  --ground-2: #efe9ec;
  --surface: #ffffff;
  --surface-2: #fbf8f9;
  --surface-sunk: #f3eef0;
  --line: #ebe3e7;
  --line-strong: #d9ccd2;

  --ink: #0d0a0c;
  --ink-2: #3a2f35;
  --muted: #6e6268;
  --faint: #9b8e95;

  --accent: #e00d4f;
  --accent-ink: #b1023f;
  --accent-wash: #fdecf2;
  --accent-line: #f6c2d4;
  --accent-deep: #83022e;
  --accent-light: #f9286b;
  --accent-rgb: 199 6 74;
  --accent-grad: linear-gradient(135deg, #83022e 0%, #c7064a 38%, #ee0f52 70%, #f9286b 100%);

  --live: #6d3df5;  --live-ink: #4f22c9;  --live-wash: #f0ebff;  --live-line: #d4c6fd;
  --ok: #0c7a45;    --ok-wash: #e4f5eb;   --ok-line: #b3ddc5;
  --warn: #8f5600;  --warn-wash: #fdf2df; --warn-line: #f0dcae;
  --halt: #b4232b;  --halt-wash: #fdecec; --halt-line: #f4cbcc;
  --dirty: #ffb547;
  --lamp-off: #d3c7cd;

  --side-bg: linear-gradient(180deg, #0d0709 0%, #1c0a12 55%, #0d0709 100%);
  --side-ink: rgba(246, 234, 239, 0.78);
  --side-faint: rgba(226, 200, 211, 0.42);
  --side-hover: rgba(255, 255, 255, 0.06);
  --side-line: rgba(255, 255, 255, 0.08);

  --display: "Poppins", system-ui, sans-serif;
  --body: "Inter", system-ui, sans-serif;
  --mono: "JetBrains Mono", ui-monospace, "SF Mono", Menlo, monospace;

  --ease: cubic-bezier(0.2, 0.8, 0.2, 1);
  --spring: cubic-bezier(0.34, 1.56, 0.64, 1);

  --r-sm: 6px;
  --r-md: 9px;
  --r-lg: 12px;
  --r-xl: 16px;

  --shadow-1: 0 1px 2px rgba(20, 10, 15, 0.05), 0 1px 1px rgba(20, 10, 15, 0.03);
  --shadow-2: 0 4px 14px -6px rgba(20, 10, 15, 0.16), 0 1px 3px rgba(20, 10, 15, 0.05);
  --shadow-3: 0 24px 48px -18px rgba(20, 10, 15, 0.28), 0 4px 12px -6px rgba(20, 10, 15, 0.1);

  --sidebar-w: 248px;
  --topbar-h: 58px;
}

:root[data-theme="dark"] {
  color-scheme: dark;

  --ground: #070506;
  --ground-2: #110d0f;
  --surface: #110d0f;
  --surface-2: #1a1418;
  --surface-sunk: #0c090a;
  --line: #2a2226;
  --line-strong: #3b3036;

  --ink: #f4eef1;
  --ink-2: #d2c4cb;
  --muted: #a3949b;
  --faint: #76686f;

  --accent: #ff3d7f;
  --accent-ink: #ff8ab0;
  --accent-wash: #2a0c18;
  --accent-line: #5a1a33;
  --accent-deep: #b1023f;
  --accent-light: #ff6f9c;

  --live: #9d7bff;  --live-ink: #c3afff;  --live-wash: #1c1433;  --live-line: #3a2a6b;
  --ok: #3dc47e;    --ok-wash: #0d2418;   --ok-line: #1c4530;
  --warn: #e8b04a;  --warn-wash: #261c07; --warn-line: #493715;
  --halt: #f4626a;  --halt-wash: #2a1013; --halt-line: #4d1e22;
  --lamp-off: #3a3035;

  --side-bg: linear-gradient(180deg, #050304 0%, #10060a 100%);

  --shadow-1: 0 1px 2px rgba(0, 0, 0, 0.4);
  --shadow-2: 0 6px 18px -8px rgba(0, 0, 0, 0.6), 0 1px 3px rgba(0, 0, 0, 0.4);
  --shadow-3: 0 28px 56px -20px rgba(0, 0, 0, 0.7), 0 6px 16px -8px rgba(0, 0, 0, 0.5);
}
```

To re-skin, change only the `--accent*` group and `--accent-grad`. Keep `-wash` around 5–8% chroma of the accent and `-line` around 20–25%.

## Base

```css
* { box-sizing: border-box; }
html, body, #root { height: 100%; }
body {
  margin: 0; background: var(--ground); color: var(--ink);
  font: 13.5px/1.5 var(--body); letter-spacing: -0.003em;
  font-feature-settings: "cv11", "ss01", "tnum";
  -webkit-font-smoothing: antialiased; text-rendering: optimizeLegibility;
}
h1, h2, h3, h4 { font-family: var(--display); margin: 0; letter-spacing: -0.022em; }
a { color: var(--accent); text-decoration: none; }
a:hover { text-decoration: underline; }
::selection { background: var(--accent-wash); color: var(--accent-ink); }
:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; border-radius: var(--r-sm); }
.mono { font-family: var(--mono); font-variant-numeric: tabular-nums; }

:root[data-theme="dark"] body {
  background:
    radial-gradient(900px 520px at 85% -10%, rgb(var(--accent-rgb) / 0.10), transparent 60%),
    radial-gradient(700px 480px at -10% 30%, rgba(110, 80, 230, 0.06), transparent 60%),
    var(--ground);
  background-attachment: fixed;
}

@media (prefers-reduced-motion: reduce) {
  *, *::before, *::after {
    animation-duration: 0.01ms !important; animation-iteration-count: 1 !important;
    transition-duration: 0.01ms !important;
  }
}
```

## Type scale

| Role | Font | Size / weight | Tracking | Notes |
|---|---|---|---|---|
| Splash headline (login, hero) | display | 40px / 800, lh 1.08 | -0.035em | max ~17ch |
| Hero title | display | 26px / 750 | -0.03em | |
| Page title (h1) | display | 24px / 700 | -0.025em | one per page |
| Modal / detail title | display | 16.5–17px / 700 | | |
| Card / panel title | display | 14–14.5px / 650–700 | | |
| Body | body | 13.5px / 400, lh 1.5 | | |
| Buttons, tabs, labels | body | 13px / 600 | | |
| Help, subtitles, meta | body | 12–12.5px / 400, `--muted` | | max 60–70ch |
| Eyebrow, table head, nav section | body | 10.5–11px / 600–700, UPPERCASE | 0.04–0.1em | `--faint` or `--muted`; page eyebrow uses `--accent` |
| Big number (KPI) | body | 26–28px / 750, lh 1.1 | -0.03em | tabular; unit beside it at 12px `--faint` |
| Code, keys, IDs | mono | 11.5–12.5px / 500 | | `--faint` when secondary |

## Layout

- **Shell:** grid `var(--sidebar-w) minmax(0,1fr)`. Sidebar is sticky and full height. Main column: sticky translucent topbar (58px), page body, then a slim 34px footer.
- **Page:** `padding: 26px 28px 80px; max-width: 1280px` (`1480px` for wide data pages). Content rises in on mount.
- **Grids:** 14–16px gaps. KPI row: 4 columns → 2 at ≤1100px → 1 at ≤640px. Two-column overview: `minmax(0,1.55fr) minmax(0,1fr)`.
- **Editor layout:** form column plus a 320px sticky side column (`top: 74px`) for summaries and actions. Collapses at ≤1100px.
- **Settings layout:** 216–230px sticky section nav plus a detail panel. Below 1080px the nav becomes a horizontal scroll row of chips.
- **Forms:** 2-column grid, `gap: 16px 18px`. Long fields span both columns.
- **Breakpoints:** 1180, 1100, 1080, 900 (sidebar turns into an off-canvas drawer, all grids collapse to 1 column, page padding goes to 16px), 720, 640.
- Always use `minmax(0, 1fr)` in grid tracks and `min-width: 0` on flex children so long text truncates instead of overflowing.

## Components

### Shell, sidebar, topbar

```css
.shell { display: grid; grid-template-columns: var(--sidebar-w) minmax(0, 1fr); min-height: 100%; }
.sidebar {
  position: sticky; top: 0; height: 100vh; display: flex; flex-direction: column; z-index: 20;
  background: var(--side-bg); color: var(--side-ink);
}
.nav { padding: 10px 12px 12px; display: flex; flex-direction: column; gap: 2px; flex: 1; overflow-y: auto; }
.nav-section {
  padding: 18px 10px 7px; font-size: 10.5px; font-weight: 700; letter-spacing: 0.1em;
  text-transform: uppercase; color: var(--side-faint);
}
.nav-item {
  position: relative; display: flex; align-items: center; gap: 10px; width: 100%;
  padding: 8px 11px; border: 0; border-radius: 8px; background: none; cursor: pointer;
  font: 500 13.25px var(--body); color: var(--side-ink); text-align: left;
  transition: background 0.13s ease, color 0.13s ease;
}
.nav-item svg { opacity: 0.75; flex: none; }
.nav-item:hover { background: var(--side-hover); color: #fff; text-decoration: none; }
.nav-item.on {
  background: linear-gradient(90deg, rgb(var(--accent-rgb) / 0.22), rgb(var(--accent-rgb) / 0.08));
  box-shadow: inset 0 0 0 1px rgba(255, 127, 166, 0.18); color: #fff; font-weight: 600;
}
.nav-item.on svg { opacity: 1; color: #ff8ab0; }
.nav-item.on::before {
  content: ""; position: absolute; left: -12px; top: 7px; bottom: 7px; width: 3px;
  border-radius: 0 3px 3px 0; background: linear-gradient(180deg, #ff7fa6, #f9286b);
}
.nav-count { margin-left: auto; font: 500 10.5px var(--mono); color: var(--side-faint); }

.topbar {
  position: sticky; top: 0; z-index: 15; height: var(--topbar-h);
  display: flex; align-items: center; gap: 14px; padding: 0 28px;
  background: color-mix(in srgb, var(--surface) 86%, transparent); backdrop-filter: blur(10px);
  border-bottom: 1px solid var(--line);
}
:root[data-theme="dark"] .topbar { background: rgba(7, 5, 6, 0.78); }

@media (max-width: 900px) {
  .shell { grid-template-columns: 1fr; }
  .sidebar { position: fixed; inset: 0 auto 0 0; width: var(--sidebar-w); transform: translateX(-100%);
    transition: transform 0.2s ease; box-shadow: var(--shadow-3); }
  .sidebar.open { transform: none; }
  .topbar { padding: 0 14px; }
}
```

Topbar content, left to right: a back button when nested (32px square, nudges left 2px on hover), a breadcrumb trail (muted, current crumb in `--ink` at 650), a spacer, status chips (32px pills tinted by status), the theme toggle, then the user menu. The user block sits in the sidebar footer and opens a popover menu upward.

### Page header

```css
.phead { display: flex; align-items: flex-end; gap: 16px; flex-wrap: wrap; margin-bottom: 22px; }
.phead-text { flex: 1; min-width: 260px; }
.phead-eyebrow { font-size: 11px; font-weight: 700; letter-spacing: 0.08em; text-transform: uppercase; color: var(--accent); margin-bottom: 6px; }
.phead h1 { font-size: 24px; font-weight: 700; }
.phead p { margin: 6px 0 0; color: var(--muted); max-width: 70ch; font-size: 13.5px; }
.phead-actions { display: flex; gap: 8px; align-items: center; flex-wrap: wrap; }
```

Header order: optional back link, eyebrow, title, one-line description, then actions on the right. Put at most one primary button in the actions.

### Cards and panels

```css
.card, .panel, .section {
  background: var(--surface); border: 1px solid var(--line); border-radius: var(--r-lg);
  box-shadow: 0 1px 2px rgba(20, 12, 16, 0.04);
}
.panel { border-radius: 14px; overflow: hidden; box-shadow: none; }
.card-head, .panel-head { display: flex; align-items: center; gap: 12px; padding: 16px 20px; border-bottom: 1px solid var(--line); }
.card-head h3, .panel-head h3 { font-size: 14.5px; font-weight: 700; }
.card-head p, .panel-head p { margin: 2px 0 0; font-size: 12.5px; color: var(--muted); }
.card-body, .panel-body { padding: 18px 20px; }

:root[data-theme="dark"] :is(.card, .panel, .section, .kpi, .stat) {
  background: linear-gradient(160deg, #161114 0%, #0b0809 100%);
  border-color: rgba(210, 150, 175, 0.10);
  box-shadow: 0 1px 0 rgba(255, 255, 255, 0.02) inset, 0 14px 30px -20px rgba(0, 0, 0, 0.9);
}
```

**Clickable cards** lift on hover: `transform: translateY(-2px); box-shadow: var(--shadow-2); border-color: var(--accent-line)`. In dark mode, add an accent glow instead: `box-shadow: 0 0 0 1px rgb(var(--accent-rgb) / .2), 0 16px 34px -20px rgb(var(--accent-rgb) / .35)`.

A **"create new" tile** is a card with a `1.5px dashed var(--line-strong)` border on `--surface-2` with centered muted text. On hover the border and text turn `--accent` and the fill turns `--accent-wash`.

Selectable tiles (choice cards, role items) show their `.on` state with `border-color: var(--accent); background: var(--accent-wash)`, or `box-shadow: 0 0 0 3px var(--accent-wash)`.

### KPIs and stats

```css
.kpis { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 14px; }
.kpi {
  display: flex; gap: 14px; align-items: flex-start; padding: 18px; border-radius: 14px;
  background: var(--surface); border: 1px solid var(--line); color: inherit;
  transition: transform 0.18s var(--ease), box-shadow 0.18s var(--ease), border-color 0.18s ease;
}
.kpi-icon { width: 42px; height: 42px; border-radius: 12px; display: grid; place-items: center; flex: none;
  background: var(--accent-wash); color: var(--accent); }
.kpi-icon.ok { background: var(--ok-wash); color: var(--ok); }
.kpi-icon.warn { background: var(--warn-wash); color: var(--warn); }
.kpi-icon.live { background: var(--live-wash); color: var(--live); }
.kpi-label { font-size: 12.5px; font-weight: 600; color: var(--muted); }
.kpi-value { font-size: 26px; font-weight: 750; letter-spacing: -0.03em; line-height: 1.15; margin-top: 2px; }
.kpi-foot { font-size: 12px; color: var(--faint); margin-top: 2px; }

.stat { position: relative; overflow: hidden; padding: 16px 16px 14px; border: 1px solid var(--line); border-radius: var(--r-lg); background: var(--surface); }
.stat::before { content: ""; position: absolute; inset: 0 0 auto 0; height: 3px; background: var(--accent-grad); opacity: 0.85; }
```

A KPI in a bad state flips the whole tile: `border-color: var(--halt-line); background: var(--halt-wash)` with the value in `--halt`.

### Hero banner (overview pages only)

A rounded 16px block on `linear-gradient(120deg, var(--accent-deep), #c7064a 60%, var(--accent-light))`, with a soft radial highlight in the top-right and a dotted overlay (`radial-gradient(rgba(255,255,255,.14) 1px, transparent 1px)` at 18px, masked to fade in from the left). It holds white text: an eyebrow at 75% opacity, a 26px title and 85%-opacity copy. Buttons on it are `.btn-white` (solid white, accent text) and `.btn-glass` (`rgba(255,255,255,.12)` fill, `.25` border, blur 6px). Use at most one per app.

### Buttons

```css
.btn {
  display: inline-flex; align-items: center; justify-content: center; gap: 7px; white-space: nowrap;
  font: 600 13px var(--body); padding: 8px 14px; border-radius: var(--r-md); cursor: pointer;
  border: 1px solid var(--line-strong); background: var(--surface); color: var(--ink);
  transition: all 0.15s var(--ease);
}
.btn:hover:not(:disabled) { background: var(--surface-2); border-color: var(--accent-line); color: var(--accent-ink); }
.btn:active:not(:disabled) { transform: translateY(1px); }
.btn:disabled { opacity: 0.45; cursor: not-allowed; }

.btn-primary {
  background: var(--accent-grad); border-color: transparent; color: #fff;
  box-shadow: 0 1px 2px rgb(var(--accent-rgb) / 0.25), inset 0 1px 0 rgba(255, 255, 255, 0.15);
}
.btn-primary:hover:not(:disabled) {
  background: var(--accent-grad); color: #fff; border-color: transparent; filter: brightness(1.07);
  box-shadow: 0 4px 14px -4px rgb(var(--accent-rgb) / 0.5);
}
.btn-live { background: var(--live); border-color: var(--live); color: #fff; }
.btn-live:hover:not(:disabled) { background: var(--live-ink); border-color: var(--live-ink); color: #fff; }
.btn-danger { color: var(--halt); border-color: var(--halt-line); background: var(--halt-wash); }
.btn-danger:hover:not(:disabled) { background: var(--halt); border-color: var(--halt); color: #fff; }
.btn-danger-solid { background: var(--halt); border-color: var(--halt); color: #fff; }
.btn-danger-solid:hover:not(:disabled) { filter: brightness(1.08); color: #fff; }
.btn-ghost { border-color: transparent; background: transparent; color: var(--muted); }
.btn-ghost:hover:not(:disabled) { background: var(--surface-sunk); color: var(--ink); border-color: transparent; }

.btn-sm { padding: 5px 10px; font-size: 12px; }
.btn-xs { padding: 3px 8px; font-size: 11.5px; border-radius: var(--r-sm); }
.btn-icon { padding: 7px; }
.btn-block { width: 100%; padding: 10px 14px; font-size: 13.5px; }
```

Which button to use: **primary** for the one main action per view, **default** (outline) for secondary actions, **ghost** for tertiary actions and icon buttons, **danger** (soft) for destructive actions in a list, **danger-solid** only inside the confirm dialog. While a button is working, disable it and change its label to a present participle with an ellipsis ("Saving…", "Working…").

### Inputs and fields

```css
.input, .select, .textarea {
  width: 100%; font: 13.25px var(--body); padding: 8px 11px; border-radius: var(--r-md);
  border: 1px solid var(--line-strong); background: var(--surface); color: var(--ink);
  transition: border-color 0.13s ease, box-shadow 0.13s ease;
}
.input:hover, .select:hover, .textarea:hover { border-color: var(--accent-line); }
.input:focus, .select:focus, .textarea:focus { outline: none; border-color: var(--accent); box-shadow: 0 0 0 3px var(--accent-wash); }
.input::placeholder, .textarea::placeholder { color: var(--faint); }
.input.mono, .textarea.mono { font-family: var(--mono); font-size: 12.5px; }
.input.err { border-color: var(--halt); }
.textarea { resize: vertical; min-height: 68px; line-height: 1.5; }
.select { appearance: none; padding-right: 30px; cursor: pointer;
  background-image: linear-gradient(45deg, transparent 50%, currentColor 50%), linear-gradient(135deg, currentColor 50%, transparent 50%);
  background-position: right 13px top 14px, right 8px top 14px; background-size: 5px 5px; background-repeat: no-repeat; }

.field { display: grid; gap: 6px; min-width: 0; align-content: start; }
.field-head { display: flex; align-items: center; gap: 8px; }
.label { font-size: 13px; font-weight: 600; color: var(--ink); }
.req-star { color: var(--halt); font-weight: 700; }
.field-aside { font-size: 11.5px; color: var(--faint); }
.hint { font-size: 12px; color: var(--muted); line-height: 1.5; margin: 0; }
.hint.err { color: var(--halt); }
```

A field reads top to bottom as: label row (label, required star, optional right-aligned aside such as a character count), then the control, then one line below it showing either the help text or the error. An error replaces the help text and never sits under it. Number inputs show their unit inside the field on the right (`--faint`, 11px). Password and secret inputs have a ghost eye button inside on the right, which turns `--accent` while the value is shown.

Search bar: same look as an input, with a leading icon in `--faint`. It uses `:focus-within` for the focus ring.

### Toggle

```css
.tgl {
  position: relative; flex: none; padding: 0; cursor: pointer; width: 40px; height: 23px; border-radius: 999px;
  border: 1px solid var(--line-strong); background: var(--surface-sunk);
  transition: background 0.22s var(--ease), border-color 0.22s var(--ease), box-shadow 0.22s var(--ease);
}
.tgl-knob {
  position: absolute; top: 2px; left: 2px; width: 17px; height: 17px; border-radius: 50%;
  background: #fff; box-shadow: 0 1px 3px rgba(20, 12, 16, 0.25);
  transition: transform 0.25s var(--spring), width 0.15s ease;
}
.tgl:active:not(:disabled) .tgl-knob { width: 21px; }
.tgl.on { background: var(--accent-grad); border-color: transparent; box-shadow: 0 0 0 3px var(--accent-wash); }
.tgl.on .tgl-knob { transform: translateX(17px); }
.tgl.on:active:not(:disabled) .tgl-knob { transform: translateX(13px); }
.tgl:disabled { opacity: 0.5; cursor: not-allowed; }
```

Markup: `<button role="switch" aria-checked>`. The knob stretches while pressed and springs into place. A **switch row** puts a bold title and a muted one-line description on the left with the toggle on the right, in a `--surface-2` box with a `--line` border and `--r-md` radius.

### Segmented control

```css
.seg { display: inline-flex; gap: 2px; padding: 3px; background: var(--surface-sunk); border: 1px solid var(--line); border-radius: var(--r-md); }
.seg-btn { display: inline-flex; align-items: center; gap: 6px; border: 0; background: none; cursor: pointer;
  font: 600 12.5px var(--body); color: var(--muted); padding: 6px 12px; border-radius: 6px;
  transition: background 0.2s var(--ease), color 0.2s var(--ease), box-shadow 0.2s var(--ease); }
.seg-btn:hover:not(:disabled) { color: var(--ink); }
.seg-btn.on { background: var(--surface); color: var(--accent-ink); box-shadow: var(--shadow-1); }
```

Use it for 2–5 mutually exclusive options (`role="radiogroup"`, each option `role="radio"`). Use a select when there are more.

### Slider

A 6px track filled with an accent gradient up to `--pct` and `--surface-sunk` after it. The 18px white thumb has a 2px accent border. It grows to 1.12× on hover and 1.2× while dragged, with a 6px wash ring. A mono value bubble in accent-wash floats above the thumb on hover, drag or focus. An 84px numeric input sits beside the slider for exact entry.

### Tag input

A container that looks like an input (`min-height: 38px`, focus ring via `:focus-within`). Each chip is `--accent-wash` with an `--accent-line` border, 6px radius, 12.5px/500 text, and an 18px remove button. Enter or comma adds a tag. Backspace on an empty draft removes the last tag. Pasting comma- or newline-separated text splits it into tags. Duplicates (case-insensitive) are ignored.

### Tabs

```css
.tabs { display: flex; gap: 2px; border-bottom: 1px solid var(--line); margin-bottom: 20px; overflow-x: auto; scrollbar-width: none; }
.tab { position: relative; display: inline-flex; align-items: center; gap: 7px; border: 0; background: none; cursor: pointer;
  font: 600 13px var(--body); color: var(--muted); padding: 10px 12px 12px; white-space: nowrap; transition: color 0.15s ease; }
.tab:hover { color: var(--ink); }
.tab.on { color: var(--accent-ink); }
.tab::after { content: ""; position: absolute; left: 10px; right: 10px; bottom: -1px; height: 2px; border-radius: 2px 2px 0 0;
  background: var(--accent-grad); transform: scaleX(0); transition: transform 0.25s var(--ease); }
.tab.on::after { transform: scaleX(1); }
.tab-badge { font-size: 10.5px; font-weight: 700; padding: 0 6px; border-radius: 999px; background: var(--surface-sunk); color: var(--muted); border: 1px solid var(--line); }
.tab-badge.halt { color: var(--halt); background: var(--halt-wash); border-color: var(--halt-line); }
.tab-pane { animation: fade 0.22s ease; }
```

A tab containing errors shows a `halt` badge with the error count.

### Badges, pills, lamps

```css
.badge { display: inline-flex; align-items: center; gap: 6px; padding: 2px 8px; border-radius: 999px;
  font-size: 11.5px; font-weight: 600; white-space: nowrap;
  background: var(--surface-sunk); color: var(--muted); border: 1px solid var(--line); }
.badge-dot { width: 6px; height: 6px; border-radius: 50%; background: currentColor; }
.badge.ok    { color: var(--ok);         background: var(--ok-wash);     border-color: var(--ok-line); }
.badge.warn  { color: var(--warn);       background: var(--warn-wash);   border-color: var(--warn-line); }
.badge.halt  { color: var(--halt);       background: var(--halt-wash);   border-color: var(--halt-line); }
.badge.live  { color: var(--live-ink);   background: var(--live-wash);   border-color: var(--live-line); }
.badge.accent{ color: var(--accent-ink); background: var(--accent-wash); border-color: var(--accent-line); }
.badge.solid { color: #fff; background: var(--accent-grad); border-color: transparent; }

.lamp { width: 7px; height: 7px; border-radius: 50%; background: var(--lamp-off); flex: none; }
.lamp.on   { background: var(--ok);   box-shadow: 0 0 0 3px var(--ok-wash); }
.lamp.warn { background: var(--warn); box-shadow: 0 0 0 3px var(--warn-wash); }
.lamp.halt { background: var(--halt); box-shadow: 0 0 0 3px var(--halt-wash); }
.lamp.live { background: var(--live); box-shadow: 0 0 0 3px var(--live-wash); animation: pulse 2s ease-in-out infinite; }
@keyframes pulse { 0%, 100% { opacity: 1; } 50% { opacity: 0.4; } }
```

Status is never shown by color alone: a badge always has a text label, and a lamp always sits beside text.

### Notice (inline alert)

```css
.notice { display: flex; gap: 10px; align-items: flex-start; padding: 11px 13px; border-radius: var(--r-md);
  border: 1px solid var(--line); background: var(--surface-2); font-size: 13px; line-height: 1.5; }
.notice svg { flex: none; margin-top: 1px; }
.notice.warn   { border-color: var(--warn-line);   background: var(--warn-wash);   color: var(--warn); }
.notice.halt   { border-color: var(--halt-line);   background: var(--halt-wash);   color: var(--halt); }
.notice.ok     { border-color: var(--ok-line);     background: var(--ok-wash);     color: var(--ok); }
.notice.accent { border-color: var(--accent-line); background: var(--accent-wash); color: var(--accent-ink); }
```

### Tables and key/value lists

```css
.table-wrap { overflow-x: auto; }
.table { width: 100%; border-collapse: collapse; font-size: 13px; }
.table th { text-align: left; padding: 10px 14px; font-size: 11px; font-weight: 600; letter-spacing: 0.04em;
  color: var(--muted); background: var(--surface-2); border-bottom: 1px solid var(--line); white-space: nowrap; }
.table td { padding: 12px 14px; border-bottom: 1px solid var(--line); vertical-align: middle; }
.table tbody tr { transition: background 0.12s ease; }
.table tbody tr:hover { background: var(--surface-2); }
.table tbody tr:last-child td { border-bottom: 0; }
.table tbody tr.on { background: var(--accent-wash); }

.kv { display: grid; grid-template-columns: auto minmax(0, 1fr); gap: 7px 12px; font-size: 12.5px; margin: 0; }
.kv dt { color: var(--muted); }
.kv dd { margin: 0; text-align: right; font-weight: 600; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

.codeline { display: block; font: 12px var(--mono); padding: 7px 10px; border-radius: var(--r-sm);
  background: var(--surface-sunk); border: 1px solid var(--line); color: var(--ink-2); overflow-x: auto; white-space: nowrap; }
```

Tables sit inside a card with no extra padding. IDs, timestamps and numbers go in `.mono`. Right-align numeric columns. Group rows get a `--surface-2` header row. A row selected for detail stays tinted `--accent-wash`.

### Modal and confirm

```css
.modal-layer { position: fixed; inset: 0; z-index: 60; display: grid; place-items: center; padding: 16px; }
.modal-scrim { position: absolute; inset: 0; background: rgba(14, 8, 11, 0.48); backdrop-filter: blur(3px); animation: fade 0.18s ease; }
.modal { position: relative; width: min(560px, calc(100vw - 32px)); max-height: calc(100vh - 32px);
  display: flex; flex-direction: column; background: var(--surface); border: 1px solid var(--line);
  border-radius: var(--r-xl); box-shadow: var(--shadow-3); animation: pop 0.22s var(--ease); }
.modal:focus { outline: none; }
.modal-head { display: flex; gap: 12px; align-items: flex-start; padding: 18px 20px 14px; border-bottom: 1px solid var(--line); }
.modal-head h2 { font-size: 16.5px; font-weight: 700; }
.modal-head p { margin: 4px 0 0; color: var(--muted); font-size: 12.5px; }
.modal-body { padding: 18px 20px; overflow-y: auto; display: grid; gap: 16px; }
.modal-foot { display: flex; justify-content: flex-end; gap: 8px; padding: 14px 20px; border-top: 1px solid var(--line);
  background: var(--surface-2); border-radius: 0 0 var(--r-xl) var(--r-xl); }
.confirm-icon { display: grid; place-items: center; width: 34px; height: 34px; flex: none; border-radius: 50%; background: var(--halt-wash); color: var(--halt); }
:root[data-theme="dark"] .modal { background: linear-gradient(170deg, #181215 0%, #0b0809 100%); }
```

Modal behavior:
- Render the modal through a portal with `role="dialog"`, `aria-modal="true"` and an `aria-label` taken from the title.
- When it opens, focus the first input. If it has none, focus the dialog itself.
- Esc and a click on the scrim close it, unless it is busy or must not be dismissed.
- The header holds the title, a muted subtitle, and a ghost X button on the right.
- The footer holds Cancel (ghost) and then the main action on the right.
- The confirm dialog is 440px wide. When destructive it shows a red round alert icon beside the text and uses `btn-danger-solid` with a specific verb ("Delete role", not "OK").

### Unsaved changes

The editing model is: edit freely, then save once.
- **Save bar:** when a form is dirty, a dark bar slides down over the topbar (`translateY(-100%)` → `0`, `0.35s cubic-bezier(0.34, 1.4, 0.64, 1)`). It spans from the sidebar edge to the right edge, is 58px tall, and has a `#160e12` background (`#24161c` in dark mode) with `#f4eef1` text. Its contents, left to right: an amber `--dirty` dot with a soft ring, "You have unsaved changes", a spacer, a ghost "Discard" button, then a primary "Save changes" button.
- **Changed rows** are tinted `color-mix(in srgb, var(--dirty) 8%, transparent)`. The section nav shows an amber dot next to any section with changes.
- **Per-field save:** for settings edited one at a time, show two small inline buttons beside the dirty control: a green check that saves and an X that reverts.
- Warn before navigating away from dirty state.

### Toasts

```css
.toasts { position: fixed; bottom: 20px; right: 20px; z-index: 100; display: grid; gap: 8px; max-width: min(400px, calc(100vw - 40px)); }
.toast { display: flex; gap: 10px; align-items: flex-start; padding: 11px 13px; border-radius: var(--r-md);
  background: var(--surface); border: 1px solid var(--line); box-shadow: var(--shadow-3); font-size: 13px; line-height: 1.45;
  animation: toast-in 0.22s cubic-bezier(0.2, 0.8, 0.3, 1); }
.toast.ok   { border-left: 3px solid var(--ok); }
.toast.halt { border-left: 3px solid var(--halt); }
.toast.info { border-left: 3px solid var(--accent); }
@keyframes toast-in { from { opacity: 0; transform: translateY(8px) scale(0.98); } to { opacity: 1; transform: none; } }
```

The toast container is `role="status" aria-live="polite"`. Success toasts auto-dismiss. Error toasts stay until closed and say what failed and what to do next.

### Empty, loading

```css
.empty { text-align: center; padding: 48px 20px; color: var(--muted); display: grid; justify-items: center; gap: 6px; }
.empty-icon { width: 46px; height: 46px; border-radius: 14px; display: grid; place-items: center; margin-bottom: 6px; background: var(--accent-wash); color: var(--accent); }
.empty h4 { font-size: 14.5px; color: var(--ink); margin: 0; }
.empty p { margin: 0 0 10px; max-width: 48ch; font-size: 13px; }

.skeleton { border-radius: var(--r-sm); background: linear-gradient(90deg, var(--surface-sunk) 25%, var(--surface-2) 50%, var(--surface-sunk) 75%);
  background-size: 200% 100%; animation: shimmer 1.4s linear infinite; }
@keyframes shimmer { from { background-position: 200% 0; } to { background-position: -200% 0; } }
```

An empty state has an icon tile, a short title, one sentence explaining why the view is empty, and the action that fills it. Loading skeletons match the shape of the content they replace. Never show a bare spinner for page content.

### Avatar and user menu

Avatars are round, with 1–2 initials taken from the name or email, and the font size set to 0.38× the avatar size. They use `--accent-wash` with `--accent-ink` text and an `--accent-line` border. Elevated roles get the solid gradient. In the sidebar, avatars are `rgba(255,255,255,.1)` with white text. Popover menus use `--surface`, a `--line` border, `--r-lg` radius, `--shadow-3`, 6px padding and items at 13px. Separate groups with an `<hr>` in `--line`. They open with `pop 0.16s`.

### Login / auth split

- **Layout:** a two-column grid, `minmax(0,1.1fr) minmax(420px,0.9fr)`.
- **Left art panel:** white text over layered gradients (`radial(#f9286b at top-left)`, `radial(dark at bottom-right)` and `linear(160deg, #c7064a → #5c0221)`). Over that sits a 44px grid-line overlay at 5% white, masked to a soft ellipse. The panel holds a logo on a white chip, a 40px/800 headline, three short benefit points (each with a 26px glass icon square) and a footer line at 60% white.
- **Right panel:** a `--surface` panel with a centered card up to 400px wide that rises in on load. It contains a 24px/750 title, a muted lead line, a 16px-gap form, inputs padded 10px 12px, a full-width primary button, and inline text links in `--accent`.
- **Password strength:** a 4-segment meter, 4px tall, filling `halt` → `warn` → mid-green → `ok`.
- At ≤900px the art panel is hidden.

## Motion

```css
@keyframes rise { from { opacity: 0; transform: translateY(6px); } to { opacity: 1; transform: none; } }
@keyframes pop  { from { opacity: 0; transform: translateY(4px) scale(0.98); } to { opacity: 1; transform: none; } }
@keyframes fade { from { opacity: 0; } to { opacity: 1; } }
.page, .phead { animation: rise 0.28s var(--ease) both; }
```

| What | Duration | Easing |
|---|---|---|
| Hover color, border, background | 0.13–0.15s | ease / `--ease` |
| Button press | translateY(1px) | instant |
| Card hover lift | 0.18s, -2px | `--ease` |
| Page / panel enter | 0.28s rise (stagger later panels by ~120ms) | `--ease` |
| Menus, popovers, chips | 0.16s pop | `--ease` |
| Modal | 0.18s scrim fade + 0.22s pop | `--ease` |
| Toggle knob | 0.25s | `--spring` |
| Tab underline | 0.25s scaleX | `--ease` |
| Save bar | 0.35s slide | `cubic-bezier(0.34, 1.4, 0.64, 1)` |
| Theme switch | 0.65s circular reveal | `cubic-bezier(0.2, 0.7, 0.2, 1)` |

Motion only confirms an action or shows a change of state. Animate only `transform` and `opacity` on anything that repeats. Everything respects `prefers-reduced-motion`.

## Theme switching

On first load, read the saved theme from `localStorage` and fall back to `prefers-color-scheme`. Write it to `document.documentElement.dataset.theme`. The toggle reveals the new theme in a circle that grows from the button:

```js
function toggleTheme(event, current, apply) {
  const next = current === "dark" ? "light" : "dark";
  const root = document.documentElement;
  if (matchMedia("(prefers-reduced-motion: reduce)").matches) return apply(next);
  if (!document.startViewTransition) {
    root.classList.add("theme-fade");
    apply(next);
    return setTimeout(() => root.classList.remove("theme-fade"), 500);
  }
  const r = event.currentTarget.getBoundingClientRect();
  const x = r.left + r.width / 2, y = r.top + r.height / 2;
  const radius = Math.hypot(Math.max(x, innerWidth - x), Math.max(y, innerHeight - y));
  document.startViewTransition(() => { apply(next); root.dataset.theme = next; }).ready.then(() => {
    root.animate(
      { clipPath: [`circle(0px at ${x}px ${y}px)`, `circle(${radius}px at ${x}px ${y}px)`] },
      { duration: 650, easing: "cubic-bezier(0.2, 0.7, 0.2, 1)", pseudoElement: "::view-transition-new(root)" }
    );
  });
}
```

```css
::view-transition-old(root), ::view-transition-new(root) { animation: none; mix-blend-mode: normal; }
::view-transition-new(root) { z-index: 2; }
html.theme-fade, html.theme-fade * {
  transition: background-color .45s ease, background .45s ease, color .45s ease, border-color .45s ease, box-shadow .45s ease, fill .45s ease !important;
}
```

In React, flush the state update synchronously inside the transition callback (`flushSync`). The sun/moon icon spins in (`rotate(-120deg) scale(.4)` → none, 0.55s).

## Icons

- Use the Lucide set, outline style only, with `strokeWidth` 1.9. Default size is 17px: 15px inside small buttons, 12–14px inside chips, 18px in alert circles.
- Icons are `aria-hidden`. An icon-only button needs an `aria-label` and a `title`.
- Nav icons sit at 75% opacity and go to 100% when active.
- Icon tiles (KPI, empty state, list rows) are rounded squares at 34–46px with radius 9–14px. They use the wash of their tone, or the accent gradient with a white glyph when "on".

## UX rules

- **Copy:** sentence case everywhere except eyebrows. Use short verbs on buttons ("Save changes", "Add role", "Discard"). Use a real ellipsis character in loading labels ("Saving…"). Don't put exclamation marks in system messages.
- **Hierarchy per view:** one h1, at most one primary button, and at most one hero.
- **Disclosure:** put rarely used settings behind a dashed-top "Show advanced" row. It is mono, uppercase, 10.5px, and turns accent-wash on hover.
- **Destructive actions** always go through the confirm dialog. Name the object being destroyed and the consequence.
- **Validation:** validate a field when it loses focus and again on submit. Show the message under the field in `--halt` and give the field a red border. Keep the user's input.
- **Feedback:** every action produces a visible change within 100ms (pressed state, disabled with a label change, skeleton or toast).
- **Truncation:** use single-line ellipsis plus a `title` attribute for IDs and names, and clamp descriptions to two lines.
- **Keyboard:** everything is reachable by Tab and shows a visible focus ring. Esc closes overlays. Enter submits forms. Tabs and segmented controls use proper ARIA roles.
- **Contrast:** body text uses `--ink`/`--ink-2`. Use `--faint` only for meta text of 11px or larger, never for anything the user has to read to act.
- **Responsive:** test at 1440, 1100, 900 and 390px widths. Nothing scrolls horizontally except tables and tab strips.

## Checklist before shipping a screen

- [ ] Only tokens are used: no raw hex values outside the token block, apart from the documented one-off gradients.
- [ ] Checked in both light and dark mode.
- [ ] Hover, focus, active, disabled, loading, empty and error states are all designed.
- [ ] Machine values are mono with tabular figures.
- [ ] Status shows a text label as well as color.
- [ ] Works at ≤900px: drawer sidebar, single-column grids.
- [ ] Reduced motion is respected.
