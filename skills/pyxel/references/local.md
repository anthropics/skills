# Playtest with Python and Pyxel

Use the game's Python environment. Find the installed API and examples there.

```sh
python -c "from importlib.metadata import version; from pathlib import Path; import pyxel; print(version('pyxel'), Path(pyxel.__file__).parent)"
```

Read `__init__.pyi` for Pyxel, `cube/__init__.pyi` for Cube and `examples/` for runnable programs. Check the version before borrowing an API. Run only trusted code.

## Compare a hit with a late swing

From the skill folder, run `python examples/check_star_bell.py`. The [check](../examples/check_star_bell.py) calls the same update and draw methods as [Star Bell](../examples/star_bell.py). In the printed folder, compare the PNGs for each press at 1×.

| Press Right | Frame 35 | Frame 36 | Frame 40 |
|---|---|---|---|
| 32 | Winding up | Gold spark at (84, 60), score 1 | HIT |
| 36 | Still idle | Starting the swing, score 0 | LATE |

Open `bell.png` from that folder with the [sprite review](sprites.md#inspect-the-sheet-and-the-scene). It contains the four poses from image bank 0. The screenshots show the actual background, overlaps and effects.

To adapt this check, separate initialization from the call to `pyxel.run`. Initialize once with `headless=True`. On each tick, send presses and releases with `pyxel.set_btn`, call update and draw, inspect the state and screen, then call `pyxel.flip()`. Send a press only on the first tick of a hold. Stop after a fixed number of frames. Save absolute paths before initialization because Pyxel can change the working directory.

Star Bell uses its own round timer, so `game.reset()` starts the second attempt. For a game that uses `pyxel.frame_count` or other global state, replay each case in a fresh process. Fix any generators the game uses, including `random.seed`, `pyxel.rseed` and `pyxel.nseed` for noise. A headless check leaves input feel, real playback and target-device performance to verify in play.

## Inspect a resource

For a `.pyxres` file, save this script in a scratch folder. Run it with `python inspect_tile.py /absolute/path/to/platformer.pyxres` using the file in Pyxel's `examples/assets`. It reads the first tile of row 17, then checks its top-left pixel in the source image.

```python
from pathlib import Path
import sys
import pyxel

resource = Path(sys.argv[1]).resolve()
pyxel.init(8, 8, headless=True)
pyxel.load(str(resource))
tilemap = pyxel.tilemaps[0]
u, v = tilemap.pget(0, 17)
bank = pyxel.images[tilemap.imgsrc]
index = bank.pget(u * 8, v * 8)
print(tilemap.imgsrc, u, v, index, f"{pyxel.colors[index]:06x}")
```

For a larger region, copy its pixels with `Image.blt` and save at scale 1 as in the local check. Inspect the drawn frame too if the game changes the bank, palette or camera during play.
