# Simulation archetypes

A catalogue of proven parameter-driven simulation patterns. Most teaching
requests match one of these — start here, reuse the pattern, and adapt the
assets and labels. Each entry gives the **phenomenon**, the **parameters**
(controls), the **bindings** (parameter → what changes), **correctness notes**
(the real relationship to honor), and the **syllabus topics** it serves.

All of these are 2D and build cleanly with inline SVG or Canvas and vanilla JS.
None needs a library.

## Table of contents
- Physics: Ray diagram · Circuit builder · Lever/balance · Pendulum · Motion graph · Forces & friction · Sound wave
- Matter: States of matter · pH scale · Concentration/solution
- Earth & space: Orbit / moon phases
- Math: Number line / function plotter
- Biology-adjacent: Seed dispersal · Classification sort

---

## Ray diagram (lens / mirror)
- **Phenomenon:** how a lens or mirror forms an image.
- **Parameters:** object distance (slider); optionally object height; lens vs.
  mirror, converging vs. diverging (toggle); focal length (slider).
- **Bindings:** object distance → image distance via the thin-lens / mirror
  equation `1/v ± 1/u = 1/f`; magnification `m = −v/u` sets image height and
  orientation; redraw the two or three standard construction rays.
- **Correctness:** use the real equation; label real vs. virtual (sign of `v`),
  upright vs. inverted, magnified vs. diminished. Keep the object outside
  nonsensical ranges.
- **Serves:** Light, Shadows & Reflections (G6); Light / Reflection of Light /
  Effects of Light (G7); Light: Mirrors & Lenses (G8). *Cleanest test of the
  parameter→property model — good first build.*

## Circuit builder
- **Phenomenon:** current flows only in a closed loop; brightness depends on
  voltage and resistance; series vs. parallel differ.
- **Parameters:** switch open/closed (toggle); battery count or voltage
  (slider); number of bulbs; series/parallel (toggle).
- **Bindings:** closed loop → current on; `I = V/R` → bulb glow opacity/size;
  series adds resistance (dimmer), parallel keeps brightness and adds current.
  Animate electron dots along wires at a speed proportional to current.
- **Correctness:** honor Ohm's law qualitatively; an open switch means zero
  current everywhere in that loop. Don't let a short circuit render as "normal".
- **Serves:** Electricity & Circuits (G6); Electric Current & its Effects,
  Circuits & Components (G7); Current, Electricity & Magnetism (G8). *Best test
  of drag/connect interaction.*

## Lever / balance (simple machines)
- **Phenomenon:** a lever balances when the moments match.
- **Parameters:** left mass, right mass (sliders); their distances from the
  fulcrum (drag or sliders).
- **Bindings:** compute net torque `τ = m_L·d_L − m_R·d_R`; tilt the beam by an
  angle that tracks the sign/magnitude (clamp), settle to level when balanced.
- **Correctness:** balance iff `m_L·d_L = m_R·d_R`. Show the two products as live
  readouts so the learner sees the rule.
- **Serves:** Simple Machines (G6); arm-as-lever in Muscular System (G7).

## Pendulum
- **Phenomenon:** period depends on length, not on mass or (small) amplitude.
- **Parameters:** length (slider); initial angle (slider); mass (slider — the
  teaching point is that it *doesn't* change the period).
- **Bindings:** animate `θ(t)=θ₀·cos(√(g/L)·t)` for small angles; period
  `T=2π√(L/g)` shown live; length scales the string.
- **Correctness:** small-angle approximation is fine; say so if amplitude is
  large. Mass visibly changes the bob but not the period — that's the lesson.
- **Serves:** motion/time, oscillation enrichment.

## Motion graph
- **Phenomenon:** the link between motion and its distance–time / speed–time
  graph.
- **Parameters:** speed (slider); or acceleration (slider); start/stop.
- **Bindings:** a dot/vehicle moves along a track at the set speed while a graph
  draws in real time; slope of distance–time = speed; area under speed–time =
  distance.
- **Correctness:** the graph must be the true integral/derivative of the motion,
  drawn live and in sync with the moving object.
- **Serves:** Motion & Measurement (G6); Motion & Time (G7); **Graphs of Motion
  (G8)** — the natural bridge from the science engine to math plotting.

## Forces & friction
- **Phenomenon:** net force causes acceleration; friction opposes motion;
  pressure = force/area.
- **Parameters:** applied force (slider); surface friction (slider); incline
  angle (slider); contact area (slider, for the pressure variant).
- **Bindings:** draw force arrows to scale; box accelerates by `a=F_net/m`;
  friction arrow opposes motion and caps at `μN`; pressure readout `P=F/A`.
- **Correctness:** real vector sum; static vs. kinetic friction threshold; don't
  let the box move when applied force < max static friction.
- **Serves:** Force & Types of Force (G6); Motion, Force & Work (G7); Force &
  Pressure, Friction, Exploring Forces (G8).

## Sound wave
- **Phenomenon:** amplitude ↔ loudness, frequency ↔ pitch.
- **Parameters:** amplitude (slider); frequency (slider).
- **Bindings:** draw a sine wave whose height = amplitude and whose cycles =
  frequency; animate it travelling; optional loudness/pitch word readouts.
- **Correctness:** keep amplitude and frequency independent; the waveform must
  visibly match both. (Audio output is optional and must not require network.)
- **Serves:** Sound (G6, G7, G8).

## States of matter / particle model
- **Phenomenon:** temperature changes particle speed and spacing; solid→liquid→
  gas.
- **Parameters:** temperature (slider).
- **Bindings:** a box of particles (Canvas); temperature sets mean speed and
  spacing — tight lattice and jiggle when cold, free and fast when hot; cross
  thresholds to switch state label.
- **Correctness:** qualitatively honest — more heat means more kinetic energy,
  more spacing; particles don't leave the container as a liquid. Many particles
  reacting to one slider makes this a strong demo; cap the count for performance.
- **Serves:** A Journey through States of Water, Changes Around Us (G6); Changes
  – Physical & Chemical (G7); Particulate Nature of Matter (G8).

## pH scale (acids & bases)
- **Phenomenon:** acidity/basicity on a 0–14 scale with indicator color.
- **Parameters:** pH (slider), or "add acid / add base" buttons that move it.
- **Bindings:** pH → indicator solution color (red→green→violet across the
  scale) and a labeled marker on a pH bar; show example substances at that pH.
- **Correctness:** 7 is neutral; the color map should match a real universal
  indicator qualitatively.
- **Serves:** Acids, Bases & Salts; Exploring Substances: Acidic/Basic/Neutral
  (G7, G8).

## Concentration / solution
- **Phenomenon:** concentration = solute / solution volume.
- **Parameters:** solute amount (slider); water volume (slider).
- **Bindings:** solution color intensity tracks concentration; live readout in
  mol/L or g/L; saturation cap beyond which extra solute settles undissolved.
- **Correctness:** concentration falls when you add water (dilution) — a common
  misconception to confront directly.
- **Serves:** The Amazing World of Solutes, Solvents & Solutions (G8).

## Orbit / moon phases
- **Phenomenon:** day–night, moon phases, or seasons from orbital geometry.
- **Parameters:** orbital position / time of month (slider); view toggle
  (space view vs. earth view).
- **Bindings:** position of moon/earth → lit fraction seen from earth → phase;
  or earth rotation → day/night terminator.
- **Correctness:** phases come from the sun–earth–moon geometry, not earth's
  shadow (another classic misconception to get right).
- **Serves:** Beyond Earth / The Universe (G6); Earth, Moon & Sun (G7); Stars &
  Solar System (G8).

## Number line / function plotter (math)
- **Phenomenon:** how a parameter changes a number's position or a graph's
  shape.
- **Parameters:** the coefficients/values (sliders), e.g. `m` and `c` in
  `y = mx + c`, or a fraction's numerator/denominator.
- **Bindings:** sliders → redraw the line/point/bar live on a labeled axis;
  show the equation and key values.
- **Correctness:** exact plotting on a true scale; this is where you'll later
  add a reusable axis/plot helper for the math push.
- **Serves:** the math follow-on (linear functions, fractions, integers,
  proportion).

## Seed dispersal (biology, light-logic)
- **Phenomenon:** wind speed affects how far a seed travels.
- **Parameters:** wind speed (slider); seed type (toggle: winged/light/heavy).
- **Bindings:** launch a seed on a simple projectile/drag model; distance tracks
  wind speed and seed drag.
- **Correctness:** qualitative is fine; lighter/winged travels farther.
- **Serves:** Seed Dispersal (G7).

## Classification sort (biology, drag interaction)
- **Phenomenon:** grouping organisms/materials by a property.
- **Parameters:** drag items into labeled bins; a "check" toggle.
- **Bindings:** item dropped in correct bin → confirmed; wrong → bounce back or
  flag. (Not parameter-driven in the slider sense, but a strong drag-and-drop
  interaction worth supporting.)
- **Serves:** Diversity/Classification/Habitat, Sorting Materials into Groups.
