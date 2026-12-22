---
name: interactive-simulations
description: >-
  Generate a PhET-style, parameter-driven, INTERACTIVE educational simulation as
  a single self-contained offline HTML file — the learner drags a slider or
  toggles a control and watches a real phenomenon respond. Use this whenever
  someone wants an interactive science or math simulation, a "sim", a
  manipulable diagram, a virtual lab, a PhET-like activity, a "move-the-slider
  and see what happens" explainer, or wants to turn a static concept (circuits,
  light rays, states of matter, motion graphs, forces, pH, waves, orbits,
  fractions, functions) into something students can play with. Reach for it even
  when the word "simulation" isn't used — if the goal is a hands-on, offline,
  single-file interactive that teaches one concept, this is the skill. Not for
  static illustrations, slide decks, quizzes, or full web apps.
license: MIT
---

# Interactive Simulations

Build one **self-contained, offline, interactive** simulation that teaches a
single concept the way a good physical demo does: the learner changes a cause
and immediately sees the effect. This is the PhET philosophy — *implicit
scaffolding through play* — not a video, not a slideshow, not a quiz.

The output is **one `.html` file** that runs with no network, on a cheap tablet,
inside an app WebView, by double-click, forever. That single constraint shapes
every decision below, so internalize why it matters before you write code: these
simulations get **downloaded, dropped into a content system, cached onto
devices, and opened offline in the field**. A single external reference — a CDN
script, a Google Font, an `http(s)` image — turns the whole thing into a blank
screen for a child with no signal. Self-containment isn't tidiness; it's whether
the lesson works at all.

## The output contract (non-negotiable)

1. **One file.** All HTML, CSS, and JavaScript inline in a single `.html`. No
   separate `.css` or `.js` files.
2. **Zero network at runtime.** No `<script src="...">`, no `<link href>` to
   CDNs or Google Fonts, no `fetch`/`XMLHttpRequest`, no remote images. If you
   think you need a library, you almost certainly don't (see "Build with the
   platform" below); if you truly do, inline its source into a `<script>` block.
   The file must behave identically with the network cable unplugged.
3. **Images inline.** Any raster/vector asset goes in as a `data:` URI, or is
   drawn with SVG/Canvas primitives. A dropped file with an external image is a
   broken file.
4. **Touch-first.** The primary device is a finger on a tablet. Controls need
   large hit targets (≥44px), drag works with touch and mouse and keyboard,
   nothing depends on hover. Include `<meta name="viewport" content="width=device-width, initial-scale=1">`
   and never cause horizontal page scroll.
5. **Light and dark.** Respect `prefers-color-scheme`; give `<body>` an explicit
   background so it never renders as black-on-black or invisible. In light mode
   prefer a clean, near-white page background (let the stage and controls carry
   their own subtle borders for separation, rather than tinting the whole page a
   heavy grey); in dark mode use a deep, low-glare background. A bright, calm
   canvas keeps the focus on the phenomenon, not the chrome.
6. **Self-sizing.** Fills its frame responsively from ~320px wide up to a
   desktop, because it will be embedded at unknown sizes.

A reviewer (or an automated CMS check) should be able to grep the file and find
**no** `src="http`, `href="http`, `fetch(`, or `googleapis`. Write it so that
check passes.

## The interaction model: parameters → scene

Every simulation here is the same shape underneath, and holding this shape in
mind keeps sims honest, predictable, and easy to extend:

- A small **state** object of parameters the learner controls
  (`{ angle: 30, mass: 2, switchOn: true }`).
- A pure **`render(state)`** that positions, sizes, shows/hides, and colors the
  visuals purely as a function of state — no hidden mutation, no "remember what
  it was last frame" unless the physics genuinely needs time.
- **Controls** (sliders, toggles, number inputs, draggable handles) that write
  to state and call `render`.

Keep this separation even though you're writing code directly. It means the sim
can't drift into an inconsistent state, it's trivial to add a "reset", and it
leaves the door open to later export the sim as a declarative spec
(parameters + bindings) if the project ever wants a no-code editor. State in,
scene out.

**Keep controls few — 2 to 4.** Each control must cause an *immediate, visible,
continuous* change. A slider that does nothing until you release it, or whose
effect you can't see, teaches nothing. If you're tempted to add a fifth control,
you're probably building two simulations; split them.

## Pedagogy: one phenomenon, honestly shown

- **One concept per sim.** "Ohm's law: current vs. resistance" — not "all of
  electricity." Depth over coverage.
- **Show the real relationship.** Use correct physics and real units. If
  `I = V/R`, the bulb's brightness should actually track `V/R`, not a vibe. A
  simulation that lies is worse than a textbook, because it *looks*
  authoritative. Where the exact model is too heavy, approximate deliberately
  and keep it qualitatively true; don't invent behavior.
- **Make the invisible visible.** Field lines, force arrows, particle motion,
  light rays, a live value readout — surface the thing the learner is supposed
  to reason about.
- **Direct the inquiry.** Include a short "Try this" / "What do you notice?"
  line. One or two sentences. It turns aimless wiggling into a question.
- **No dead ends.** Always a reset. Ranges stay within physically sensible
  bounds so the learner can't break the model into nonsense.

## Build with the platform, not a framework

For 2D parameter-driven sims, **vanilla JavaScript with inline SVG or a
`<canvas>` is the right tool** — it's dependency-free (so trivially offline),
tiny, fast on weak hardware, and completely under your control.

- **SVG** when the scene is discrete shapes you reposition (a lever, a circuit,
  a ray diagram, labeled parts). Easiest to make crisp, styleable, and
  accessible. Bind attributes (`x`, `cx`, `transform`, `opacity`) to state.
- **Canvas** when you have many moving things (particles, waves, fields) or need
  per-pixel/animated rendering. Use `requestAnimationFrame`, size for
  `devicePixelRatio`, and avoid allocating inside the draw loop.
- Reach for a bundled-inline physics/math helper only for genuinely hard cases
  (real collision dynamics). Most middle-school science is algebra you can write
  in ten lines.

Performance matters because the target hardware is slow: prefer transforms over
layout thrash, cap particle counts (a few hundred, not thousands), and don't
animate when nothing is changing.

## Accessibility (it's a teaching tool for everyone)

- Every control has a visible `<label>` and is keyboard-operable (native
  `<input type="range">` gets this for free — prefer it).
- Live readouts use `aria-live="polite"` so the current value is announced.
- Never encode meaning in color alone (add labels, patterns, or shapes).
- Honor `prefers-reduced-motion`: keep the interactivity, drop gratuitous
  animation.
- Maintain readable contrast in both themes.

## Workflow

1. **Pin the concept.** What single phenomenon? What grade/level? What does the
   learner *manipulate*, and what do they *watch change*? If the request is
   vague, decide the sharpest version and state your choice — don't build a
   diffuse everything-sim.
2. **Match an archetype.** Read `references/archetypes.md` and see if a known
   pattern fits (ray diagram, circuit, states of matter, motion graph, lever,
   pendulum, pH, wave, orbit, number line/function). Reuse its parameters,
   bindings, and correctness notes instead of reinventing. The archetypes are
   mapped to common middle-school science and math topics.
3. **Write the parameter plan.** Before coding, list the state fields, each
   control (type + range + units), and what each one changes in the scene. This
   is the spec; get it right on paper and the code is mechanical.
4. **Build the single file** against the output contract. Structure: title →
   stage (the visual) → controls panel → live readouts → one-line "notice"
   prompt → reset.
5. **Verify.** Read `references/offline-and-webview.md` and self-check against
   the checklist there. Confirm no external references, that it responds on
   touch, and that it renders in both themes. If you can open it, open it; if
   you can take a screenshot, do, and check the phenomenon actually responds to
   the controls.

## Reference files

- `references/archetypes.md` — a catalogue of proven simulation patterns, each
  with its parameters, bindings, correctness notes, and the syllabus topics it
  serves. **Read this first** when starting a sim; most requests match one.
- `references/offline-and-webview.md` — the self-containment rules in detail,
  how to inline assets, WebView/tablet gotchas, the automated validation check a
  content system can run on a dropped file, and the optional declarative-export
  idea. Read before finalizing.

## Example

**Request:** "A sim for Grade 8 — show how the image moves when you change where
an object is in front of a convex lens."

**Parameter plan:**
- State: `{ objectDistance: 40 }` (cm, slider 10–120).
- Scene: a convex lens fixed at origin, principal axis, an upright object arrow
  at `-objectDistance`, two standard construction rays, and the image arrow
  computed from the thin-lens equation `1/v − 1/u = 1/f` (fixed `f`).
- Binding: slider → `objectDistance` → recompute `v`, image height
  (magnification `−v/u`), redraw arrows and rays.
- Readouts: object distance, image distance, "real/virtual", "magnified/
  diminished/inverted".
- Notice: "Move the object toward the lens — when does the image flip from real
  to virtual?"

That plan is the whole sim; the HTML just renders it. Build from the plan, not
from a blank canvas.
