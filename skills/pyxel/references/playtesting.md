# Playtesting with pyxel-mcp

For a project without an MCP server, use the [local replay and asset checks](local.md).

Choose the smallest observation that distinguishes two explanations. Did the game receive the press, accept the action, apply the rule and show the outcome? Stop at the first unexpected difference. A successful tool call means the observation completed. Check the gameplay result separately.

Use `pyxel_info` for versions, example paths and the clock when available. Check the client's `run` schema or `pyxel://run-snapshots-schema` for supported options. The basic replay works on pyxel-mcp 1.5+. History and line tracing need 1.7+. Use the alternatives below on older servers.

## Replay a player action

Find `10_platformer` in `pyxel_info.examples`. Read `pyxel://examples/10_platformer` for the controls and substitute the example's absolute path below so its assets resolve.

```json
{
  "script": "/absolute/path/10_platformer.py",
  "frames": 30,
  "inputs": [{"frame": 0, "buttons": ["KEY_RIGHT"]}],
  "until": "__main__.player.x >= 16",
  "snapshots": [
    {"kind": "state", "frame": "end", "attrs": ["__main__.player.x"]},
    {"kind": "screen_image", "frame": "end", "inline": true, "scale": 2}
  ]
}
```

Check `until_met`, the position and the PNG. Replay with `inputs: []`. The player should stay at x = 0. If a condition accepts both success and failure, inspect which branch was reached. A test for x = 0 alone can match the starting position before the player ever moves.

## Schedule the input

- Each run starts fresh at frame 0. To extend a route, replay the schedule with a larger budget. Use the same `random_seed` (0–4294967295) for Python's `random` and Pyxel's `rndi` and `rndf`. Starting with pyxel-mcp 1.8.1 it also seeds `pyxel.noise`. On 1.7.0 or 1.8.0, set `pyxel.nseed(7)` before the first noise sample in a test copy. A game can set its own seeds. Independent generators, wall time and external data can still vary.
- A `buttons` list replaces the held set. Jump while walking with `["KEY_RIGHT","KEY_SPACE"]`, then send `["KEY_RIGHT"]` to release Space. Use `[]` to release everything. A new press needs a release between attempts. Axes also persist until replaced.
- Mouse position persists. Wheel deltas, text and dropped files apply for one frame. Combine simultaneous inputs in one entry.
- With callbacks, inspect completed update/draw pairs. A manual `flip()` presents a frame and `show()` retains a static image. If the game exits before the scheduled press, the input cannot explain that outcome. Check the completed frame count and any interrupted frame.
- With `clock: "realtime"`, allow more than frames divided by game FPS in `timeout` seconds, including setup. For code that waits on audio or elapsed time between frames, use `realtime: true` where supported.

## Compare nearby attempts

Run [Star Bell](../examples/star_bell.py) in place. Here the first right arrow press starts the swing at frame 32. Keep the three frames ending at the first score.

```json
{
  "script": "/absolute/path/examples/star_bell.py",
  "frames": 48,
  "inputs": [{"frame": 32, "buttons": ["KEY_RIGHT"]}],
  "until": "score > 0",
  "snapshots": [
    {"kind": "state", "last": 3, "attrs": ["swing", "score", "result"]},
    {"kind": "screen_image", "last": 3, "inline": true, "scale": 2}
  ]
}
```

The swing starts at 0. Frames 34, 35 and 36 show swing ticks 2, 3 and 4. On 36 the star disappears, sparks appear and the score becomes 1. To see recovery, remove `until` and use `frames: [32, 35, 36, 44]` in place of `last`. On an older server, find the event with `until` and `frame: "end"`, then replay using explicit frame numbers.

Move just the press. On the first star, frames 29 and 35 still work. At 28 the bell strikes early and at 36 it strikes late. Pressing Left at 32 tests direction independently of timing. For a different game, find a success and a nearby miss and narrow the gap one input at a time. If success is intermittent, check several neighboring frames before treating a boundary as continuous.

Try the same press after a mistake. Press Right at 21, release at 22 and press again at 32. The recovery pose can yield to a new swing. Compare with holding Right straight through 32. If a game prompts for an action it still ignores, check when the input gate opens relative to the visible recovery pose.

To check the entire round, press Right, Left and Right at 32, 92 and 152. Run through frame 179 to see the final score. Try R at 180 and inspect the next attempt. A final score of zero alone cannot distinguish a successful reset from a game that never awarded points.

On pyxel-mcp 1.7.0, request `state` at frames 0, 36, 96, 156, 179 and 180, or trace the award and reset lines. Expect scores 0, 1, 2, 3, 3 and 0.

If the server lists the `changes` snapshot kind, try `{"kind":"changes","on":["score"],"attrs":["result"],"inline":true}` on the same route without `until`. Allow 182 frames to see the frame after the reset. Compare `before` with `values` in each event and match its frame to the summary's `images`. Check `unavailable_frames` for gaps and `omitted` for events beyond the limit. Watch a value that changes at the event. A timer that advances every frame spends the available samples immediately.

## See what happened before drawing

When a collision immediately resets the player, the completed frame shows the restart. On 1.7+, read the main script and select an executable line **inside** the contact branch, such as the call to reset. Use the current one-based line number. A condition line can run once per enemy even when nobody collides.

For Star Bell, add this field to the run above to see the moment before the score changes. Confirm the line containing `self.score += 1` if the source has changed.

```json
{
  "trace": [{"line": 87, "attrs": ["age", "self.score", "self.swing"]}]
}
```

On the same frame 36 the trace shows score 0 and the completed state shows 1. To check a repeated sound, trace its `pyxel.play` line and let the action finish. Inspect `hits` and each retained event's `frame`, `order`, `completed` and `unavailable`. Add `stop: true` to finish the first frame reaching a branch. Leave it off to count repetitions. Imported modules are outside line tracing.

| Observation | Where the names come from |
|---|---|
| `state`, `until`, stored history | Bound update object (`score`), or module for a free function. Use `__main__.player.x` for a script global in either case. |
| `trace` | Names as written at that line, including locals such as `age` and attributes such as `self.score`. |

Use stored fields for history and tracing. A property can run game code when read by an explicit frame snapshot or condition. For a computed Cube component, try a single explicit frame or `frame: "end"` on normal completion.

## Choose the evidence

Use a small `screen_grid` rectangle for exact palette indices. Inspect `screen_image` at native scale for composition. For several PNGs, 1.7+ accepts `inline: true` with `last` or a list of up to 12 frames without paths. Range strings and older multi-frame captures need an absolute `output_pattern` ending in `.png` with a literal `{frame}`. Up to 12 PNGs are embedded per call. Match them by frame number. Compare saved PNGs with `diff_frames` or use the [scene review](terrain.md#scroll-or-animate-the-scenery) to isolate unexpected changes at a fixed camera.

Check the approach, contact and recovery in motion. For a `video` snapshot use an inclusive `start_frame`, exclusive `end_frame` and the game's numeric `fps` (or `"game"` if listed in the schema). Playback defaults to 30 even for a 20 FPS game. The [Star Bell clip](../assets/star-bell.gif) uses the three successful presses above with no retry, frames 0 through 224 at 30 FPS and scale 3. Leave time to read the result. Verify actual timing, performance and sound on the intended target when they matter.

## Diagnose a missed event

- **Condition missed.** Inspect `exit_status`, `frame_count`, `until_met`, `until_unresolved_frames` when available, `log` and snapshot warnings. A missing name can look like a false condition. A null result means the condition was never evaluated.
- **No progress.** Observe a value or small area expected to change. With `stall_window_frames`, capture state or a grid on consecutive frames. An idle menu can legitimately repeat.
- **Tool error.** Read `errors` and any completed observations. For `validate`, check the actual drawing or input path before editing. An opaque full-screen backdrop can replace a clear. See `pyxel://validation-patterns`.
- **After a fix.** Repeat the failing and neighboring cases with the same seed, timing and camera. Keep the schedule and decisive frames when someone else needs to reproduce the result.
