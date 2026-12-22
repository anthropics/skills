"""Pyxel sprite study. Press Space to ring the bell and Left or Right to turn."""

from pathlib import Path

import pyxel


SIZE = 16
COLKEY = 2
WINDUP_TICKS = 4
SWING = (1,) * WINDUP_TICKS + (2,) * 3 + (3,) * 5


def build_assets():
    # Spaces in the source separate the four 16-pixel poses on each row.
    sheet = Path(__file__).with_name("handbell.txt").read_text(encoding="ascii")
    pyxel.images[0].set(0, 0, sheet.splitlines())
    pyxel.sounds[0].set("d4a4", "t", "74", "f", 7)


class Bell:
    def __init__(self):
        self.tick = None
        self.facing = 1

    def update(self):
        if pyxel.btnp(pyxel.KEY_LEFT):
            self.facing = -1
        elif pyxel.btnp(pyxel.KEY_RIGHT):
            self.facing = 1

        if self.tick is None:
            if pyxel.btnp(pyxel.KEY_SPACE):
                self.tick = 0
        else:
            self.tick += 1
            if self.tick == len(SWING):
                self.tick = None
        if self.tick == WINDUP_TICKS:
            pyxel.play(0, 0)

    def draw(self):
        pyxel.cls(5)
        pyxel.rect(0, 20, 48, 4, 1)
        pose = 0 if self.tick is None else SWING[self.tick]
        pyxel.blt(16, 4, 0, pose * SIZE, 0, self.facing * SIZE, SIZE, COLKEY)
        if self.tick in (WINDUP_TICKS, WINDUP_TICKS + 1):
            x = 33 if self.facing == 1 else 14
            pyxel.line(x, 9, x + self.facing, 8, 10)
            pyxel.pset(x + self.facing, 11, 7)


if __name__ == "__main__":
    pyxel.init(48, 24, title="Handbell", fps=30)
    build_assets()
    bell = Bell()
    pyxel.run(bell.update, bell.draw)
