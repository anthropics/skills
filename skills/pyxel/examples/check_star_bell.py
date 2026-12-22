"""Play a hit and a late swing with Pyxel alone. Save native PNGs for review."""

from pathlib import Path
from tempfile import mkdtemp

import pyxel

from star_bell import Game


def check(output):
    game = Game(headless=True)
    sheet = pyxel.Image(64, 16)
    sheet.blt(0, 0, pyxel.images[0], 0, 0, 64, 16)
    sheet.save(str(output / "bell.png"), 1)

    for press, expected in ((32, "HIT"), (36, "LATE")):
        game.reset()
        for frame in range(41):
            if frame in (press, press + 1):
                pyxel.set_btn(pyxel.KEY_RIGHT, frame == press)
            game.update()
            game.draw()
            if frame in (22, 32, 35, 36, 40):
                pyxel.screen.save(str(output / f"press-{press}-{frame}.png"), 1)
            if game.score != int(expected == "HIT" and frame >= 36):
                raise AssertionError((press, frame, game.score))
            if frame == 36 and expected == "HIT" and pyxel.pget(84, 60) != 10:
                raise AssertionError("missing gold spark at contact")
            pyxel.flip()
        if game.result != expected:
            raise AssertionError((press, game.result))
        print(f"Right on {press} -> {game.result}, score {game.score}")


if __name__ == "__main__":
    folder = Path(mkdtemp(prefix="star-bell-")).resolve()
    print(folder)
    check(folder)
