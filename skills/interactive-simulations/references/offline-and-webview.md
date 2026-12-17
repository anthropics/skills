# Offline & WebView: self-containment, validation, delivery

These simulations are authored once, downloaded as a file, dropped into a
content system, synced to devices, and opened **offline inside an app WebView**.
This document is the detail behind the output contract in `SKILL.md`: how to
guarantee the file survives that journey, how a content system can automatically
validate a dropped file, and how a host app renders it.

## Why self-containment is the whole game

The device opening this file may have no network — a tablet in a rural
classroom, a WebView with no base URL, a file opened by double-click. Anything
the browser would have to *fetch* (a CDN script, a Google Font, a remote image,
an API call) simply fails, and a failed dependency usually means a blank screen.
So the file must be **complete on its own**. Treat every external reference as a
bug that breaks the lesson for the child who needs it most.

## The self-containment rules

1. **One `.html` file.** Inline all CSS in `<style>` and all JS in `<script>`.
   No sibling `.css`/`.js`.
2. **No runtime network.** Forbidden in the shipped file:
   - `<script src="http...">`, `<link href="http...">` (CDNs, Google Fonts)
   - `fetch(`, `XMLHttpRequest`, `navigator.sendBeacon`, `import` from a URL
   - `<img src="http...">`, `background: url(http...)`, remote `@font-face`
3. **Inline every asset.** Convert images to `data:` URIs
   (`data:image/png;base64,...`) or draw them with SVG/Canvas. Fonts: prefer the
   system font stack (`system-ui, sans-serif`); if a specific font is essential,
   embed it as a base64 `@font-face` — but usually don't bother.
4. **Self-sizing, touch-first, themed** — as in the contract: viewport meta,
   responsive from ~320px, ≥44px hit targets, works on touch and keyboard, light
   and dark via `prefers-color-scheme`, explicit `<body>` background.

A small base64 image is fine; a 5MB photo inlined as base64 is not. Keep the
total file lean (aim for well under a few MB) so it syncs and caches cheaply. If
art is heavy, simplify or redraw it as vectors.

## Automated validation (the CMS drop-zone check)

A content system that accepts a dropped `.html` can verify offline-safety
mechanically before publishing. Reject the file (with a clear message) if any of
these match — this is the gate that guarantees it will work on-device:

```
# Any hit below = reject as "not offline-safe"
src\s*=\s*["']https?:            # external scripts/images
href\s*=\s*["']https?:           # external stylesheets/fonts (allow mailto:, #anchors)
@import\s+url\(\s*["']?https?:   # CSS imports
\bfetch\s*\(                     # network calls
\bXMLHttpRequest\b
new\s+WebSocket
\bnavigator\.sendBeacon\b
url\(\s*["']?https?:             # remote CSS url()
```

Also sanity-check: the file is valid HTML with exactly one top-level document,
is under a size cap (e.g. 5MB), and contains no obviously dangerous constructs
for your threat model. Because the file runs sandboxed and offline, the surface
is small — but the "no network" check is what protects the offline promise.

Pair the automated check with the human review the content workflow already
does; the machine guarantees offline-safety, the human judges pedagogy.

## How a host app renders it

The file is stored as text, synced, cached locally, then handed to a web view as
a **string** — no hosting, no URL, no network.

**Web (iframe `srcdoc`):**
```js
const iframe = document.createElement('iframe');
iframe.srcdoc = simHtml;          // the cached HTML string
iframe.sandbox = 'allow-scripts'; // scripts yes; no same-origin, no network needed
```

**Flutter / mobile WebView:**
```dart
// webview_flutter
WebViewController()
  ..setJavaScriptMode(JavaScriptMode.unrestricted)  // sims need JS
  ..loadHtmlString(simHtml);                         // in-memory string, offline
```

Gotchas worth designing for, so the sim behaves in a WebView:
- **JavaScript may be off by default** on some mobile WebViews — the host must
  enable it; nothing the file can do about that, but keep the JS standard
  (no exotic APIs) so it runs once enabled.
- **Gesture conflicts:** if the view sits inside a scrollable, horizontal slider
  drags can be stolen by the scroll. Keep controls as native `<input
  type="range">` (best touch behavior) and don't rely on tiny drag targets.
- **No persistent storage assumptions:** `localStorage` may be unavailable or
  wiped in a WebView. Don't require it; the sim should be fully functional fresh
  each open. A remembered setting is a nice-to-have, never load-bearing.
- **Viewport:** always include the viewport meta, or mobile WebViews render at
  desktop width and everything looks tiny.

## Optional: a declarative export path

The `state → render(state)` architecture in `SKILL.md` leaves a door open. If a
project later wants a no-code editor instead of generating fresh code each time,
the same simulations can be expressed as a **declarative spec** — a JSON of
parameters (type, range, units) and bindings (parameter → asset property →
mapping) — interpreted by one shared runtime. You don't need this now, and the
generated single-file approach is simpler to ship, but keeping `render` pure and
state explicit means a sim built today could be mechanically converted to such a
spec tomorrow without a rewrite. Design for it; don't build it until asked.
