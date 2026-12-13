"""Ring on the marked side as the star crosses the arrows. R retries the round."""

from pathlib import Path

import pyxel

from handbell import COLKEY, SIZE, SWING, WINDUP_TICKS, build_assets

SIDES = (1, -1, 1)
BEAT = 60
CONTACT = 36
TOLERANCE = 3
BELL_Y = 60
SPEED = 2
MARK_Y = BELL_Y - WINDUP_TICKS * SPEED


def lane(side):
    return 81 if side == 1 else 62


class Game:
    def __init__(self, *, headless=False):
        pyxel.init(144, 88, title="Star Bell", fps=30, headless=headless)
        build_assets()
        pyxel.images[0].set(
            0,
            SIZE,
            [
                "222a222",
                "22a7a22",
                "2aa7aa2",
                "a77777a",
                "2aa7aa2",
                "22a7a22",
                "222a222",
            ],
        )
        background = Path(__file__).with_name("winter.txt")
        pyxel.images[1].set(0, 0, background.read_text(encoding="ascii").splitlines())
        pyxel.sounds[1].set("a3d4f4a4", "t", "6543", "f", 6)
        pyxel.sounds[2].set("b2e2", "p", "43", "f", 8)
        self.reset()

    def reset(self):
        pyxel.stop()
        self.time = -1
        self.score = 0
        self.swing = None
        self.facing = 1
        self.side = SIDES[0]
        self.result = ""
        self.done = False

    def update(self):
        if pyxel.btnp(pyxel.KEY_R):
            self.reset()
        if self.done:
            return
        self.time += 1
        beat, age = divmod(self.time, BEAT)
        if age == 0:
            self.side = SIDES[beat]
            self.result = ""
            self.miss = "MISS"
            self.swing = None

        if self.swing is not None:
            self.swing += 1
            if self.swing == len(SWING):
                self.swing = None
        # A fresh press can interrupt the recovery pose after a miss.
        if not self.result and (self.swing is None or SWING[self.swing] == 3):
            left = pyxel.btnp(pyxel.KEY_LEFT)
            right = pyxel.btnp(pyxel.KEY_RIGHT)
            if left != right:
                self.facing = -1 if left else 1
                self.swing = 0

        # Judge the strike once, even though the pose lasts three updates.
        if (
            self.swing == WINDUP_TICKS
            and age <= CONTACT + TOLERANCE
            and not self.result
        ):
            if self.facing == self.side and abs(age - CONTACT) <= TOLERANCE:
                self.score += 1
                self.result = "HIT"
                pyxel.play(0, 1)
            else:
                self.miss = "OTHER SIDE" if self.facing != self.side else "EARLY"
                pyxel.play(0, 0)
        if age > CONTACT + TOLERANCE and not self.result:
            self.result = (
                "LATE"
                if self.swing is not None and self.swing <= WINDUP_TICKS
                else self.miss
            )
            pyxel.play(0, 2)
        self.done = self.time == BEAT * len(SIDES) - 1

    def draw(self):
        pyxel.cls(0)
        pyxel.blt(0, 0, 1, 0, 0, 144, 75)
        pyxel.text(5, 5, "STAR BELL", 7)
        for i in range(len(SIDES)):
            color = 10 if i < self.score else 5
            x = 106 + 7 * i
            pyxel.line(x - 2, 7, x + 2, 7, color)
            pyxel.line(x, 5, x, 9, color)
            if i < self.score:
                pyxel.pset(x, 7, 7)
        pyxel.text(126, 5, f"{self.score}/{len(SIDES)}", 10)
        x = lane(self.side)
        age = self.time % BEAT
        if not self.result:
            draw_cue(x, age)
        elif self.result == "HIT" and self.swing is not None:
            draw_sparks(x, self.swing - WINDUP_TICKS)
        pose = 0 if self.swing is None else SWING[self.swing]
        pyxel.blt(64, 52, 0, pose * SIZE, 0, self.facing * SIZE, SIZE, COLKEY)

        if self.done:
            label = (
                "PERFECT!"
                if self.score == len(SIDES)
                else f"{self.score} OF {len(SIDES)}"
            )
            label += "   R TO RETRY"
        else:
            key = "LEFT" if self.side < 0 else "RIGHT"
            if self.result:
                label = self.result
            elif self.swing is not None and SWING[self.swing] != 3:
                label = "SWING" if self.swing < WINDUP_TICKS else self.miss
            elif age + WINDUP_TICKS <= CONTACT + TOLERANCE:
                label = f"PRESS {key} AT THE MARK"
            else:
                # A new swing can no longer reach this star in time.
                label = ""
        pyxel.text(
            (144 - len(label) * pyxel.FONT_WIDTH) // 2,
            79,
            label,
            10 if self.result == "HIT" else 7,
        )


def draw_cue(x, age):
    y = BELL_Y + (age - CONTACT) * SPEED
    # Leave one clear pixel between the star and each arrowhead.
    for sign in (-1, 1):
        edge = x + sign * 7
        height = TOLERANCE * SPEED
        for dy in (-height, height):
            pyxel.line(edge, MARK_Y + dy, edge - sign * 2, MARK_Y + dy, 6)
        for dy in range(-1, 2):
            pyxel.pset(x + sign * (5 + abs(dy)), MARK_Y + dy, 7)
    if y >= -4:
        tail = 1 if age // 3 % 2 else -1
        pyxel.pset(x + tail, y - 11, 15)
        pyxel.pset(x - tail * 2, y - 6, 9)
        pyxel.line(x, y - 8, x, y - 5, 10)
        pyxel.blt(x - 3, y - 3, 0, 0, SIZE, 7, 7, COLKEY)


def draw_sparks(x, tick):
    # The first bright points form at the rim. Let them separate and fade.
    radius = tick + 3
    for i in range(8):
        angle = i * 45
        dx = round(pyxel.cos(angle) * radius)
        dy = round(pyxel.sin(angle) * radius)
        if 2 <= tick <= 4 and i % 2:
            pyxel.line(x + dx - 1, BELL_Y + dy, x + dx + 1, BELL_Y + dy, 10)
            pyxel.line(x + dx, BELL_Y + dy - 1, x + dx, BELL_Y + dy + 1, 10)
        if tick < 6 or i % 2:
            pyxel.pset(x + dx, BELL_Y + dy, 7 if i % 2 and tick < 5 else 10)


if __name__ == "__main__":
    game = Game()
    pyxel.run(game.update, game.draw)
