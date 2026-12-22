# Backgrounds, terrain and tilemaps

## Compose the view at game size

For a fixed view, draw a whole-screen backdrop when that gives a landmark or a stretch of scenery its natural shape. Use 8×8 cells for ground the level reuses or edits. Split a prop or a layer out when it moves, can change, or must pass in front of the player. A single screen can use all three.

![Star Bell at 144×88 with a gold star falling between the cabin and lamp](../assets/star-bell.png)

In [Star Bell](../examples/star_bell.py) the [winter backdrop](../examples/winter.txt) uses small, tightly grouped lights in the distant village and longer runs of snow on the near branches. The roof, window and lamp frame the two lanes. Follow the star from dark sky across the ridge into the quieter blue around the actor. At the mark, one pixel of blue separates the star from each white arrow. If the gap disappears, the three shapes read as a single bar.

For another scene, trace the paths of the smallest moving objects first. Move a competing highlight, compress the contrast of a distant layer or interrupt a line that touches the character's face. Keep recognizable shapes at the edges of the view. Check where they cross the action as the camera moves.

Block in the largest shapes in a few palette colors. At 1×, what identifies this particular place before the small details go in? In a side view, overlap silhouettes and use the available light and dark colors to separate near and far forms. In an overhead view, compose the open floor and the masses around it together. Give a memorable feature room to stand out. Put smaller marks where they describe the material, its construction or what has happened there.

For a painted or generated backdrop, frame the reference to the game's viewport and place the character at its final height on the proposed ground line. Crop and reduce one representative view using the project palette. Compare it with the reference at game size. If the far ridge merges into the roof or a doorway fills in, adjust those color groups on the final grid before preparing adjacent views. The [cable-car stop](design.md#draw-for-decisions) shows one such repair. Keep a copy of the original painting for later crops.

Look at the complete background alone, then with the actual player and smallest interactive object in place. If a landmark disappears at game size, change its shape or the patch of color behind it. If the eye keeps going to the same patch of incidental texture, reduce its contrast or break up the repetition. With a scrolling view, check the composition when the landmark enters and leaves the frame.

## Start with the route through the room

Place the spawn, destination and the important choice or obstacle at game scale. Try the route with the real movement speed, character footprint and camera. For a top-down doorway, walk through it from both sides and brush its jamb. For a platform, approach the lip, miss a jump and land on the far edge. Adjust the geometry while a few temporary tiles still describe the whole encounter.

For a tall prop in a top-down room, put its blocked footprint at the base. Draw the actor and prop in order of their ground contact when the actor can pass on either side. A canopy that always hangs overhead can use a separate front layer. Place pickups, spawns and exits in world coordinates and keep their positions when swapping decorative tile variants.

## Build the joins the level uses

Draw a patch of the two neighboring materials at game size, then divide it on the tile grid. Start with the connections present in the route. For a shoreline that bends, include a straight run, an outside corner and the corresponding inside corner. A Pyxel tilemap cell stores only its source tile, without a per-tile flip or rotation, so each orientation of a bank or corner needs its own 8×8 region in the image bank. Join the foam or a bank shadow across those cells. A one-tile channel also needs opposing banks that read one tile apart. Variants can change the interior stones or tufts while retaining the edge pixels needed by their neighbors.

Use the bundled tool on a [native-size or exported atlas](pyxel.md#review-an-exported-atlas). Suppose a row-major atlas contains water at cell 0, shore at 1 and grass at 2. For a straight bank with water on the left, put these rows in `bank.txt` using the IDs from your own exported rectangle.

```text
0 1 2 2
0 1 2 2
0 1 2 2
```

```sh
python "<skill-dir>/scripts/review_art.py" tiles shore.png --layout bank.txt --output bank-review.png
```

Inspect the assembled patch at native size. A bank shadow can connect along a straight shore and leave a hole inside a bend. If you cut the tiles from a painted patch, add `--reference original.png` to compare this layout with the original at 1×, including its intended transparency. The review then places the layout, the reference and the differing pixels side by side, and the tool reports the affected tile bounds on a mismatch.

For interchangeable variants of the **same** terrain connection, add `--same-border 2 3 4`, for example, when those cells should share their outer pixel ring. The tool compares the edges after applying the layer's colkey, including variants absent from the sample layout. The centers can vary freely. Use separate groups for different joins. Where edges intentionally vary, assemble their legal neighbor pairs and inspect the combined shape.

Choose decorative variants when building the map, or derive them from fixed world coordinates. Re-rolling a pebble when the camera moves makes the ground shimmer. Verify that switching between two passable variants also preserves the game's collision rule. See [bank and tilemap inspection](pyxel.md#inspect-the-asset-at-the-right-point) to trace the actual IDs.

## Review a screenful in play

Fill the visible area and scroll it by a few tiles. Look for a single bright pebble repeating in a line, long stripes where tile edges meet, and high-contrast detail behind the player's head or pickups. Quiet a recurring mark or vary its placement across compatible tiles. Put the smallest item and a moving actor back into the busiest part of that terrain before adding more variants. Two perfectly seamless floors can differ sharply in how easy it is to find a key on them.

Check the camera extremes, occlusion and behavior together. Walk behind and in front of a tall prop and across each decorative variant. Look at an entrance from the approach. Can someone see where to go and whether the door is open or locked? A threshold continuous with the floor helps distinguish a doorway from a window. For connected rooms, cross the exit and hold the direction through arrival to catch an immediate return trip. For an unexpected collision, inspect the tile IDs under the actor and the game's collision mapping.

## Scroll or animate the scenery

Derive each scrolling layer's pixel offset from the same world camera on every draw. For a repeating 64-pixel strip at half speed, start at `-((camera_x // 2) % 64)` in screen space and draw copies 64 pixels apart until the right edge is covered. Use the actual width of the repeating art. Set the world camera for the terrain and actors, then reset it for the HUD. Sweep the camera through a wrap in both directions and check the extremes of any nonrepeating layer.

For wind, water or a light, keep a still drawing of the place. Animate the part that moves and leave fixed structures anchored. Choose a few distinct phases, watch the last-to-first step at game speed, and check that moving water continues downstream through the wrap. A fixed-camera capture makes stray changes visible. For a reflection that occupies a 16×8 rectangle at (32, 40), capture the same view at several phases and run:

```sh
python "<skill-dir>/scripts/review_art.py" scene still.png --compare ripple1.png ripple2.png --allow-change 32 40 16 8 --output reflection-review.png
```

Use native-size opaque PNGs of the layer or scene, with actors and HUD held still. Each frame is compared with the first. Green shows changed pixels inside the allowed area. Unexpected changes appear in pink and the command exits with status 1. Repeat `--allow-change` for other intended regions. With `--zoom 2` or more, the review outlines each allowed region in gray. The same check can protect the rest of a scene during a local repaint. Inspect the animation or revised detail itself at 1×.
