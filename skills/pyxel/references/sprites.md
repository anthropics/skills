# Sprites and action sets

## Establish the character in one pose

Start at the size and camera angle the player will see. Place an item on the floor where it drops and beside the other items that occupy that space. For an 8×8 key, see whether the bow, shaft and tooth distinguish it from a potion before adding another shade. Line up characters at their actual blit origins to judge their relative scale.

Match the edge treatment in the [game's reference frame](artwork.md#establish-the-look-in-one-gameplay-frame). For a closed outline, [follow the whole silhouette](artwork.md#finish-the-pixels) on a contrasting ground in each pose, including the face, held items and feet. Check the inside of a bent elbow and the gap between legs as closely as the outside. At 1× follow the line again where it crosses the actual ground. Ink that matches the floor can disappear for an entire stretch. For selective outlines, use the reference's light direction and edge treatment to decide where a line starts and ends.

Keep one reference pose for each character. Pick a point the game positions, such as the ground point between the boots, and preserve it across directions and actions. Leave room for a raised wing or a tool at full extension. Trimming each frame to its visible pixels can pin a jumping character to the floor or enlarge a crouch. Reuse stable groups such as the face and jacket. After mirroring a pose, check the item hand, asymmetric emblems and light direction.

Give palette **indices** jobs across the set. Choose which index carries the silhouette, the lit face, the far limb and the identifying accent. A recolored enemy can share the poses, but its warning cue still needs to stand out against the level. Reserve the sprite's actual blit colkey for holes and the area outside it. Index 0 can be visible ink in a different blit. Keep existing project palettes and bank layouts when extending a game.

One compact bank layout for a 16×16 actor is to store its poses across a row, draw from a common point between the boots, and remap just the clothing index for a variant. Here the boots meet the ground at local `(8, 16)`, clothing uses index 8, and holes use index 2.

```python
def draw_actor(x, ground_y, pose, facing_left, coat):
    pyxel.pal(8, coat)
    pyxel.blt(x - 8, ground_y - 16, 0, pose * 16, 0,
              -16 if facing_left else 16, 16, 2)
    pyxel.pal()
```

This assumes the default remapping on entry. If the scene already uses a lighting remap, restore that mapping after the actor draws. Inspect the recolored actor in the lit scene, especially where its accent crosses a wall of similar color.

## From a reference image to the bank

Draw tiny sprites on their final grid. For a detailed character, use a [reference image the current art tools can actually use](artwork.md) to establish proportions, lighting and costume. For a cast, line up simple silhouettes at the intended visible heights on one ground line. Keep that size drawing beside the design when producing the first finished pose. Compare the face, equipment and outline at 1× before using that pose as the reference for other views and actions. For a painted background, compose the [whole viewport](terrain.md#compose-the-view-at-game-size).

For an integer-enlarged sprite with uniform blocks, sample one pixel per aligned block. Uneven blocks or soft edges need a different treatment. Rebuild the silhouette and identifying features on the target grid, then resolve the edge into opaque ink or transparency. Inspect the widest pose before slicing so a weapon tip or detached spark does not end up in another cell.

Choose the palette roles before importing. Two browns can map to one index and erase the distinction between near and far legs. Compare the unconverted face, limbs and small openings with what comes out of the bank. Set the project palette before import as described in [2D graphics](pyxel.md#bring-a-transparent-png-into-an-image-bank).

## Give the action readable poses and timing

Pick poses around the action the player needs to read. For a tool swing, draw the preparation, working pose and recovery from the same grip. Give the moving part enough room before trimming a sheet. Keep a rigid part's size, attachment and outline consistent with the viewpoint.

Place each pose at the same actor origin to look for jitter. Then play the actual path. During a planted portion of a side-view walk, follow the same point on the same boot in **world pixels**. If the actor advances 2 px between two sampled poses and the boot moves back 2 px within the sprite, the boot stays on the ground. Include the updates for which each pose is held. Adjust stride, pose timing or displacement when the foot visibly slides. If the feet keep walking into a wall, drive the walk cycle with distance traveled after collision. Choose the distance per pose from the stride in the artwork. For integer pixel distances, `walk[(distance // pixels_per_pose) % len(walk)]` selects the cell. Give airborne frames and intentional skids their own motion.

Loop a walk through its last-to-first step. Check both contacts: a sequence can loop smoothly and still step twice with the same leg. For a one-shot, replay idle → action → recovery → idle and try triggering the action again. Inspect the frame where the effect or collision happens, the visible contact point and the sound onset. Check both directions if the effect is offset from the body.

For action footage or an existing long animation, select poses for the cue, contact and follow-through and assign their holds in updates at the game's FPS. Keep the root and palette shared across the selection. Sample the first and last displayed frames of each hold. Use the actor's reference drawing for parts meant to stay still if the source makes the face or clothing flicker.

The [handbell example](../examples/handbell.py) puts these pieces together with the standard palette. Run it with Pyxel, press Space to swing, and use Left or Right to turn. The [source sheet](../examples/handbell.txt) is a plain bitmap with four 16×16 poses side by side. Each hex digit is one palette index. The face and body keep their positions as the arm and bell move. The windup holds for four updates and the strike for three. The update starts the sound once, on the first strike update, while the draw callback keeps the strike pose visible. Try lengthening the windup: the pose, cue and sound follow the same timing change.

[Star Bell](../examples/star_bell.py) reuses the sheet and timings in a game. Compare a ring that catches the star with one that misses. The same strike pose can accompany either outcome. Attach the sparks and reward sound to the successful catch so a missed swing cannot suggest a score.

## Inspect the sheet and the scene

Review native-size source art or an [exported image bank](pyxel.md#review-an-exported-atlas) with the bundled tool. Number the cells from zero across each row. For the handbell, use `bell.png` from the [local check](local.md) or export image 0 at `x=0, y=0, w=64, h=16`. List the poses through the return to idle, using the same colkey as the game.

```sh
python "<skill-dir>/scripts/review_art.py" sprites bell.png --size 16 16 --frames 0 1 2 3 0 --colkey 2 --outer-ink 0 --output bell-review.png
```

Read the 1× silhouettes first: dark ink can vanish on the dark row and pale ink on the light one. Compare against what appears behind the actor in play with `--background behind.png`, an opaque crop the size of one cell: the floor in a top-down view, the wall or sky in a side view. The Changes row marks new pixels in green, cleared pixels in pink and recolored pixels in yellow. With `--loop`, it also compares the last pose to the first. Changes in the hand are expected during a swing. Unexpected changes in the face are a reason to inspect the source cells.

Use `--outer-ink` for a closed, single-color outside stroke. Try this on the [three bells](artwork.md#finish-the-pixels) from the skill directory.

```sh
python scripts/review_art.py sprites assets/bell-cells.png --size 20 20 --colkey 2 --outer-ink 0 --zoom 6 --output bells.png
```

Read the **Outline** row alongside the color view. Coordinates start at the cell's top left.

| Mark | What to look at |
|---|---|
| Gray | The outside edge, including the cell boundary. Transparent ground connects horizontally and vertically. Inspect enclosed holes separately. |
| Pink | Exposed fill where the specified ink was expected. Check the marked pixel and its transparent neighbors for a missing stroke. This fails the check. |
| Yellow | Ink directly behind the edge, or a solid 2×2 block of exposed ink. The first bell has a second layer starting at (6, 8). Follow the stroke through the corner and remove unplanned weight. |
| Green | A one-pixel bump or notch between flat stretches, or an abrupt change of step length along a slope. Follow the shape through the marked run. The handbell actor's cap has a deliberate projecting brim. |

Yellow and green flag places to inspect. They leave the exit status unchanged. The step check samples only the outermost profiles from four sides. Trace overlaps, internal lines and short curves yourself. Compare the cleaned edges at 1× and in motion. The two right-hand bells have identical outline maps, yet different highlights and shadows.

To inspect a planted boot, add `--origins` with one drawn world X Y pair per sample. For instance, for poses `0 1 0` sampled at horizontal offsets 0, 2 and 4 px, use `--frames 0 1 0 --origins 0 0 2 0 4 0`. Use actual movement after collision, before camera scrolling, and art facing the sampled direction. The World row compares consecutive samples inside the current cell. Gray ink stayed at the same world pixel. Look for pink and green edges around a foot that should be planted. A swinging foot is supposed to move. When the whole body travels with the actor, export only the lowest rows of each pose, for example `h=4` with `--size 16 4`, so the World row shows the feet alone. To check the wrap, include the first pose again at its position in the next cycle.

To try this with installed artwork, locate `10_platformer.py` through `pyxel_info`. Open `assets/platformer.pyxres` beside it with `read_image`. Choose image 0 and `x=0, y=16, w=24, h=8`, and set an absolute `render_path` ending in `player.png`. These are the two ground poses and the falling pose used by `Player.draw`. The two ground poses form a short loop.

```sh
python "<skill-dir>/scripts/review_art.py" sprites player.png --size 8 8 --frames 0 1 --loop --colkey 2 --output player-review.png
```

Play the action at game speed with [scheduled input](playtesting.md). Check that the player can see the cue in time and that the effect lands where the pose indicates.

## Draw an effect around the event

Choose a shape the player can recognize in one frame at game size. A rising dust puff communicates movement differently from a spark that opens at the point of contact. Start an impact on the update that registers the hit. Give it an origin in world pixels and its own age if it continues after the actor moves away. Advance particles in `update` so drawing the same state twice reproduces the same frame.

Use the project palette for the flash and decay. At 8×8 a bright core that shrinks to two dark sparks can remain readable for the whole effect. Try it over the lightest and busiest ground it can hit. Inspect the frame before impact, the first active frame and the first clear frame, including a miss. A strike cue and a confirmed hit may need different effects.
