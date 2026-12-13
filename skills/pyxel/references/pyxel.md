# 2D graphics, tilemaps, and sound

## Implement with Pyxel

Initialize the display before accessing its banks. Load shared resources during setup. With `pyxel.run(update, draw)`, advance the game in `update` and draw from that state. Use `btn` for held movement and `btnp` for an action that fires on press. A static picture can use `show()`. For an interactive web target use callbacks, since manual `flip()` is desktop-only.

- **Sprite drawing.** `pyxel.images[0].set(x, y, rows)` takes one hex digit per pixel and ignores whitespace. Draw the region with `blt`, supplying the sprite's transparent palette index as `colkey`. A negative width mirrors the sprite. When a project uses a custom palette, apply its `.pyxpal` with `pyxel.load_pal` or assign `pyxel.colors[:] = colors` before importing images that must map to it.
- **World and screen coordinates.** Apply `pyxel.camera(x, y)` for the world, then reset with `pyxel.camera()` before drawing a screen-space HUD. Restore any clip, palette remap, or dithering used for a local effect before drawing layers that should retain their normal appearance.
- **Tilemaps.** Each cell references an 8×8 region in its source image. `tilemap.pget(tx, ty)` takes tile coordinates, while `pyxel.bltm` takes its source rectangle in pixels. `Tilemap.collide` accepts the moving rectangle and displacement in pixels and returns the allowed displacement. The bundled `10_platformer` shows how to apply it.
- **Sound.** Use `Sound.set` for tracker notes, `Sound.mml` for a score, or `Sound.pcm` to load recorded audio. Choose channels for music and effects so triggering one preserves the parts that should continue. Check the event that starts playback as well as the sound slot it selects.

Keep the region, blit origin and colkey together when indexing frames in a bank. Name clips by action so changing a source rectangle does not change input or collision logic. For producing the source cells see [sprites and action sets](sprites.md). For composing scenery and connecting 8×8 regions see [backgrounds and tilemaps](terrain.md).

Use the installed declarations for exact parameters and the [Pyxel API reference](https://kitao.dev/pyxel/api-reference/) for behavior.

### Bring a transparent PNG into an image bank

An image bank stores a palette index at every pixel. The optional `colkey` tells `blt` or `bltm` which source index to skip on that draw. Omit it for an opaque layer. In the handbell example the outside of each pose uses index 2, the black outline uses index 0, and drawing the sprite with `colkey=2` preserves the black line.

Pyxel 3's `Image.load` reads the PNG's RGB values, including those hidden under zero alpha. For binary-alpha artwork, fill transparent pixels with the exact RGB of the intended colkey in an **import copy**. Choose a palette color that no opaque pixel uses, and resolve partially transparent edges on the target grid first. This example keys the standard palette's index 2.

Save the example as `pack_sprite.py` beside `actor.png` and run `python pack_sprite.py "<skill-dir>"`, passing the folder containing this skill. It uses the same PNG reader as the review command, including for indexed and 16-bit images.

```python
from pathlib import Path
import sys

from PIL import Image

sys.path.insert(0, str(Path(sys.argv[1]) / "scripts"))
from review_art import read_image, save_png

key_rgb = (126, 32, 114)
source = Path(__file__).with_name("actor.png")
image, _ = read_image(source, single_png=True)
rgba = image.convert("RGBA")
mask = rgba.getchannel("A")
if any(mask.histogram()[1:255]):
    raise ValueError("resolve partially transparent edges on the sprite grid")
if any(color == (*key_rgb, 255) for _, color in rgba.getcolors(rgba.width * rgba.height)):
    raise ValueError("choose a colkey unused by the opaque artwork")
packed = Image.new("RGB", rgba.size, key_rgb)
packed.paste(rgba, mask=mask)
save_png(packed, source.with_name("actor-for-bank.png"), inputs=[source])
```

After loading the copy at `(u, v)`, check that `bank.pget(u + x, v + y) == colkey` exactly where the source alpha was zero. This catches an opaque edge rounded to the key during import. Then draw the sprite over the actual floor.

If a palette uses the same RGB for ink and transparency, preserve their indices. For indexed art in project palette order, write the visible pixels' original indices and set the transparent pixels to the destination colkey. For an RGBA source, use alpha to assign the key and map opaque colors only to visible slots. `Image.pset` accepts individual indices and `Image.set` accepts rows of hex digits for indices 0–15. A `.pyxres` can store the resulting bank.

`pyxel.save` writes banks, tilemaps and audio but not the palette. With a custom palette, also call `pyxel.save_pal` on a sibling `.pyxpal` of the same name so `pyxel.load` and the resource readers restore it. `pyxel.load` replaces the objects in `pyxel.images`, so read `pyxel.images[0]` again after loading instead of reusing an earlier reference when you verify the reloaded bank.

## Inspect the asset at the right point

The four readers take a local path in `script`. A `.pyxres` loads directly with its matching sibling `.pyxpal` when present. A trusted Python script exposes the banks it has prepared by its first `run`, `show`, or `flip`. To inspect pixels produced later during gameplay, capture the screen with `run`.

| Question | Observation |
|---|---|
| Which colors are in the palette or used by image banks? | `read_palette` returns RGB colors and used indices. |
| Is the intended sprite in the bank? | `read_image` takes an `image` index and `x, y, w, h` in pixels. Set `inline: true` to see the crop. For numeric pixels, select at most 4,096 pixels per request. |
| Which tile is drawn at this location? | `read_tilemap` takes a `tilemap` index and `bbox: [x, y, w, h]` in tiles. Inspect `sampled_region`, `tiles`, and `imgsrc`. A cell referencing tile (0, 0) can have visible artwork. |
| What does the selected cue sound like? | `read_audio` takes one sound or music slot. Listen to the WAV for timbre and balance. The `notes` field describes tracker data. Use the render for MML or PCM. |

To trace a wrong-looking tile, use `read_tilemap` on the affected row. Try this on `assets/platformer.pyxres` beside the bundled `10_platformer.py`. It selects eight cells starting at tile (0, 17).

```json
{
  "script": "/absolute/path/assets/platformer.pyxres",
  "tilemap": 0,
  "bbox": [0, 17, 8, 1],
  "inline": true
}
```

The returned tile pair `[u, v]` identifies the artwork. For a numbered `imgsrc`, inspect that bank with `read_image` at pixel `(8*u, 8*v)` with width and height 8. If both the map and the tile look right, check the game's source rectangle, transparency, and camera in a rendered frame.

To hear sound 0 from an editor resource, substitute its absolute path in this `read_audio` call.

```json
{
  "script": "/absolute/path/game.pyxres",
  "target": {"sound": 0},
  "inline": true
}
```

The result includes duration, peak amplitude, and a local WAV path. An inline WAV limit of 4 MiB applies. To investigate a missing cue, listen to the slot in isolation, then [check when the game requested it](playtesting.md#see-what-happened-before-drawing). Look for another play or stop on the same channel, including on the same update. A trace of the call site tells you that execution reached the line. Listen during play to judge the actual mix. If playback is unavailable, report the measurements you actually checked.

## Review an exported atlas

Use the [art review tool](../scripts/review_art.py) on a native-size source PNG or export a bank rectangle with `read_image` and an absolute `render_path`. Work from the game project. In the [sprite](sprites.md#inspect-the-sheet-and-the-scene), [terrain](terrain.md#build-the-joins-the-level-uses) and [scene](terrain.md#scroll-or-animate-the-scenery) commands, substitute the folder containing this skill for `<skill-dir>`. Use Python with Pillow, or replace `python` with `uv run --script`.

Supply the palette and transparency the layer actually draws with. The tool defaults to Pyxel's standard 16 colors. Use `--palette game.pyxpal` for a custom palette and `--colkey INDEX` for the index the blit skips. A PNG with its own transparency can be reviewed by alpha alone. If you also supply a colkey, the tool flags opaque source pixels it would erase. For roles that share an RGB value, use an indexed PNG in project palette order or inspect the bank indices directly.

Choose a writable output directory. A clean review returns status 0. When the tool finds an artwork issue, it writes the review PNG and returns status 1. For partial alpha, colors outside the palette, or opaque pixels erased by a colkey, the message identifies the cell and the first affected pixel within it. An input or save error returns status 2 and preserves any previous review.

## Older projects and distribution

Pyxel 3 removed pre-2.0 resource loading and the old MML syntax. When migration is requested, keep the originals and convert a copy of a legacy resource in a compatible Pyxel 2 editor. Check the converted banks and audition rewritten music. See the [current MML commands](https://kitao.dev/pyxel/mml-studio/mml-commands.html).

When a packaged game is requested, run `pyxel package game game/main.py` from the parent of the game directory, substituting the actual directory and entry point. Include the assets at the paths used by the game. Exercise the resulting `.pyxapp` with `pyxel play`, or convert it with `pyxel app2html` and check the generated page in a browser for a web target.
