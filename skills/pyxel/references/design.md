# Designing for the Pyxel screen

## Make the action playable

Choose an encounter that lets the player use the requested mechanic and see its consequence. In a delivery game, for example, put a parcel and a destination within reach and play one delivery before designing more streets. In an existing game, tune the encounter that prompted the request.

Set the logical resolution and sprite size together. When a hazard requires a timed response, divide the gap to the player at first sight by the closing speed in pixels per update. Play that interval at the game's configured FPS. Adjust the approach distance, speed, or warning cue if the player must act before they can read the threat.

For a new game, give the player a reason to make a different choice on the next attempt. A parcel crossing a busy street might be safe on a long route and faster through a gap in traffic. Play both. If waiting always wins or one route has no advantage, change the placement, timing or reward that creates that outcome. Vary the next encounter by changing one of those relationships while keeping the learned controls useful.

## Put the cue where the decision happens

In [Star Bell](../examples/star_bell.py), a star falls 2 pixels per update. Ringing takes four updates. A mark at the point of contact would invite the player to press eight pixels too late. The arrows sit eight pixels above the bell instead. The edges of the marker show the three updates of leeway on either side. Press the indicated arrow key as the star crosses the mark. Try early, late and opposite-side presses, then retry with R.

For your own timed interaction, measure the delay from an **accepted press** to the first active update. Follow both objects over that interval, including acceleration and scroll. Place the cue where the player must act. [Try the edges of the timing window](playtesting.md#compare-nearby-attempts) and check what was visible just before each choice. An automated success establishes that the action is possible. To judge whether the cue teaches a newcomer, watch someone try it without the solution.

## Draw for decisions

Look at an actual gameplay frame at native size. Can the player recognize the setting, locate their character, tell what they can interact with, and see where they can move? Give important objects distinct silhouettes and enough contrast against the busiest background they cross. Use the existing art and palette when extending a game.

In the [game's reference frame](artwork.md#establish-the-look-in-one-gameplay-frame), check the scale of the player against the surroundings. A door should fit the character that uses it. Look for a feature that tells you what the place is even with its labels hidden.

![Cable car, bell keeper and station entrance at 144×88](../assets/tram-stop.png)

In this 144×88 stop, the station window and timber frame read as separate shapes under the snowy roof, and the snow against the timber already describes an edge. The background was prepared from a generated picture, cropped and mapped to the standard palette. That mapping first drew the cable car's hanger in the same dark blue as the trees, so the cabin seemed to float. One light metal index now carries it from the cable to the roof. The keeper is an earlier pose of the [handbell actor](../examples/handbell.txt), standing out against the scenery's quieter edges.

When showing gameplay footage, look at the approach, the moment of interaction and the view left on screen afterward at the same integer zoom. A well-drawn starting view can scroll away to reveal repeated silhouettes or an unfinished stretch of terrain. Compare these frames with the project's accepted artwork and revise the weakest view before recording the sequence.

Place the HUD where it can coexist with the action. If the camera scrolls, follow the player's gaze on a reversal. Keep upcoming landing space in view and ease out the old lead so the camera doesn't snap ahead of the new direction. Check the HUD while the world is moving. If the objective changes, show the next meaningful action at the moment it becomes available.

## Tune feedback in play

Tie feedback to the event that caused it. For a pickup, watch the frame before contact, the disappearance or animation, and the score change. Play the same encounter while holding the action button to catch accidental repeat rewards. When a game has a retry, play it after changing score, position, or inventory so stale state is visible. Choose the checks that fit the game's rules.

For a timed action, sample the moment the player commits, the frame the rule takes effect and the first frame the player can act again. For example, a dash through a gate should show when movement starts, whether the character made it through, and where control resumes. Trigger its sound from the state change so a held input or a long animation frame plays the cue once. Listen to it with the music and other active effects. For an occupied channel or unexpected sound, [inspect the audio slot](pyxel.md#inspect-the-asset-at-the-right-point) and replay the overlap.

Let a player tell a wrong direction from a late action. In Star Bell, a successful strike removes the star, raises the score, scatters sparks and starts a rising arpeggio. A miss leaves the score alone and gives the reason for the miss. Keep the deciding information legible with sound muted. On retry, restore the game state, camera, active effects and any lingering sound that belongs to the previous attempt. Try holding a key through the transition to check whether the new attempt should accept it.

Before filling out a level, play the encounter from the least favorable camera position, including a miss or a blocked approach. Keep the input schedule and the frame that exposed a problem so the same encounter can be compared after tuning. For state, image, sound and timing observations, see [playtesting](playtesting.md).
