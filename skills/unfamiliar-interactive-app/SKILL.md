---
name: unfamiliar-interactive-app
description: >-
  Use when you need to learn an unfamiliar, opaque, real-time, or single-shot
  interactive web app through bounded read-only reconnaissance before
  committing live actions, then execute with verified state transitions and
  low-latency control.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-unfamiliar-interactive-app"
  source_revision: "unfamiliar-interactive-app-20261222"
---
# Explore and Operate an Unfamiliar Interactive App

Use when tackling an unfamiliar, opaque, real-time, or single-shot interactive web app, canvas, simulation, or embedded tool where blind trial-and-error wastes an irreversible attempt.

## 1. Run bounded read-only reconnaissance first

1. Before triggering a single-shot or timed start, inspect what can be learned without mutating state: page markup, public client assets or configuration files, in-app help/documentation panels, and any existing local recordings or reference artifacts.
2. Keep reconnaissance strictly read-only. Never alter, patch, or bypass the target application when the user asked you to operate or complete it.
3. Stop researching once you have the objective, control scheme, coordinate bounds, and primary failure modes. Deep upfront analysis hurts the run if it exhausts context or delays execution without changing the next action.

## 2. Verify capture, coordinates, and input mode before starting the clock

1. If screen recording or output capture is required, verify the recorder's duration limit, output location, and storage headroom before starting the live run.
2. Convert visual click targets to CSS viewport pixels using the exact screenshot's `imageScale` (`x = imageX / imageScale.x`, `y = imageY / imageScale.y`). Never reuse pixel coordinates measured on a downscaled preview image as CSS pixels.
3. Determine early whether the target needs discrete one-shot inputs (`click`/`press`) or sustained/frame-rate inputs (held keys, held mouse buttons, continuous pointer tracking). For sustained or real-time control, set up the browser tool `action:"vision"` (`start` -> `watch` -> `loop`) before committing to the live phase.

## 3. Switch to low-latency execution once live

1. Once a real-time or time-bounded session is running, minimize wall-clock delay between actions: keep per-turn reasoning terse and avoid long pauses while the target is active and unguarded.
2. Reuse a compiled `vision` `controller` across consecutive `loop` calls by omitting `controller` and `rules` and passing updated `memory` parameters rather than regenerating large scripts mid-run.
3. Use `state.elapsedMs`, `state.dtMs`, `state.loopFrame`, and `state.held` inside `controller` for phase timing instead of caching stale timestamps in persistent `memory`.

## 4. Verify phase transitions before advancing

1. Confirm visually that each boundary transition (dismissing a splash screen or modal, starting a run, toggling pause, switching modes) actually took effect before sending inputs for the next phase.
2. Inputs sent during loading animations, countdowns, or unfocused frames are frequently ignored; re-check the live state rather than assuming a single click or key press registered.

## 5. Close cleanly and verify deliverables

1. Stop active `vision` sessions and recordings promptly when the run concludes.
2. Verify any saved media or output files (decode/integrity check and spot-check start and end states), remove temporary scratch files and task-created tabs, and report the actual observed outcome directly.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
