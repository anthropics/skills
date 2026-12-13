---
name: pyxel
description: Create, debug, and playtest Python games made with Pyxel, including Pyxel Cube 3D. Use for game design, controls, timing, sound, pixel-art sprites, animation, effects, backgrounds, tilesets, .pyxres assets, and GLB models and motions in Cube.
license: MIT
metadata:
  version: "1.7.0"
  python: ">=3.11"
  pyxel-mcp: ">=1.7.0"
  pyxel: ">=3.0.3"
---

# Pyxel

**Build a game.** Find the decision the player gets to make. Put the cue, the action and its consequence in one playable encounter at the intended resolution. Play a success and a plausible mistake with normal controls. Can the player tell what to try next? Tune that exchange before extending the level. The [design guide](references/design.md) covers camera, timing, feedback and replay. The [Star Bell example](examples/star_bell.py) turns one sprite action into a playable round. For 3D, use the [Cube guide](references/cube.md) for scenes, models and contacts.

**Change or debug an existing game.** Find its entry point, controls, assets and target Pyxel version. Reproduce the reported behavior. Compare with a nearby case that works and look for the first point where their input, game state or rendering diverges. Use the [playtesting guide](references/playtesting.md) for input schedules, recent frames, line traces and retry checks. Preserve the game's existing style and unaffected behavior.

**Draw pixel art.** For a new game or new artwork, finish [one representative gameplay frame](references/artwork.md) before producing a set. Replace placeholder shapes with artwork drawn for the target grid. Start with silhouette, proportions, pose and negative space. Shape the light and shadow in clusters. For an outlined style, start with a deliberate one-pixel contour. [Inspect each turn and join](references/artwork.md#finish-the-pixels) at integer zoom. Correct accidental double lines, bumps and gaps. Judge the result at 1× against the actual scenery and in motion.

Use the project's palette or Pyxel's standard 16 colors unless the user asks otherwise. Reserve the [transparent index](references/pyxel.md#bring-a-transparent-png-into-an-image-bank) for holes in keyed blits. Check [sprites and action sets](references/sprites.md) across poses, time [effects](references/sprites.md#draw-an-effect-around-the-event) to their event, and compose [backgrounds and tilemaps](references/terrain.md) around the playable route.

**Inspect an asset.** For PNGs, use the [art review tool](references/pyxel.md#review-an-exported-atlas) with Pillow. For Pyxel resources, [inspect the banks locally](references/local.md#inspect-a-resource) or use the [MCP readers](references/pyxel.md#inspect-the-asset-at-the-right-point). For GLB meshes and motion clips use the [Cube tools](references/cube.md#import-a-model-and-play-its-motions). Replay the affected scene when the answer depends on what the player sees or hears.

## Work with the installed runtime

Check the game's own dependency before adopting a new API. Run its tests in that environment.

**With Python and Pyxel alone**, use the [local guide](references/local.md) for installed declarations, examples and a bounded headless replay. The [working check](examples/check_star_bell.py) sends real button edges, tests the score and saves the frames and sprite sheet for review.

**With pyxel-mcp**, use `pyxel_info` to check the server and Pyxel versions and find bundled examples. The bundled command is `uvx --from 'pyxel-mcp>=1.7.0' pyxel-mcp`. It installs Pyxel for the server.

For an unfamiliar call, ask `lookup_api` for a symbol such as `Image.set` or `cube.Node`. A partial name returns candidates. Look up a match for its declarations. To read a bundled example, append its name from `pyxel_info` to `pyxel://examples/`. To play it, pass its returned file path to `run` so its assets resolve.

## Play the change

Test a claim that could fail. Inspect state for a rule, a gameplay frame for appearance and a sequence for timing. With MCP, treat `validate` findings as leads and use `run` on a trusted entry script. If a value vanishes before drawing, [trace the branch](references/playtesting.md#see-what-happened-before-drawing) that changed it. Before sharing gameplay footage, [review the approach, action and aftermath](references/design.md#draw-for-decisions).

When a check fails, fix the cause and replay the same route and its comparison case. Report how to launch or reproduce the result, what you observed and any target behavior still unverified.
