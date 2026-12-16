# Multispectral Debug

This Agent Skill measures differences at corresponding pixel coordinates and helps trace changes through image-processing pipelines. It works with ordinary photos, screenshots, heatmaps, and multispectral renders.

## Try it with an Agent

Make this folder available to an Agent Skills-compatible client. Attach the baseline and candidate images, or give their readable paths. Identify the inputs as A and B so the reported difference has a consistent direction.

| Task | Example request |
| --- | --- |
| Compare a point | Compare the RGB values at `(40, 25)` and report B − A. |
| Compare a region | Compare the rectangle `(32, 16, 24, 24)`, report valid pixels and per-channel statistics, and save the JSON. |
| Explain a visible change | Identify representative aligned regions, distinguish a global color shift from a local contrast change, and propose one comparison to test the likely cause. |
| Trace a processing stage | Compare the extraction, fused signal, pre-LUT index, and render at the same coordinates. Report the earliest stage with evidence of the difference. |
| Check a detection change | Track the same feature through the input signal, candidate mask, and final components. Report feature retention and any added false positives. |

Include the relevant intermediate images, settings, and versions when asking for attribution. With only two final images, ask for the location and pattern of the change and the next evidence to collect.

## Use the offline RGB picker

Download [rgb-picker.html](assets/rgb-picker.html) and open it in a browser. Open one local image to sample colors or add a second aligned image of the same size. Click either image to compare the same coordinates. You can move the point with the arrow keys, pin a point for comparison, or select a region to see RGB medians and channel histograms. The tool displays RGB, Lab, and B − A differences. Larger sample sizes compare the channel medians of the two neighborhoods.

The HTML has no embedded images, external dependencies, or network requests. It composites transparency onto white. Sampling stays in the browser and does not write files. Give the original images and coordinates to the Agent if you want it to reproduce or investigate a measurement.

## Run the RGB tool directly

Use Python with Pillow and NumPy. From this folder, run the following commands after replacing the image names with your inputs.

```bash
python scripts/compare_rgb.py before.png after.png --point 40 25
python scripts/compare_rgb.py before.png after.png --roi 32 16 24 24 --histograms --output comparison.json
python scripts/compare_rgb.py before.png after.png
```

Point mode reports A, B, and signed B − A. Region and full-image modes report channel medians, the median of signed pixel differences, mean absolute differences, and the number of pixels with any changed channel. The JSON includes the selection, valid pixel count, and decoding policy.

### Usage tips

- Use the same image orientation, crop, and alignment. Equal image dimensions alone cannot establish correspondence.
- Use `--overlap` when the common top-left coordinates are known to correspond. The option crops to the shared extent.
- Use comparable opaque exports when measuring displayed colors. The script uses decoded 8-bit RGB values and excludes fully transparent coordinates by default.
- Compare the feature core, nearby surroundings, and a background region to avoid mistaking an overall shift for a local contrast change.
- Keep the pre-LUT image and LUT when investigating color mapping. With only a histogram, you can describe the distribution change and plan the next check.

[Agent instructions](SKILL.md) · [RGB comparison script](scripts/compare_rgb.py)
