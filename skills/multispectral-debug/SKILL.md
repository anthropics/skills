---
name: multispectral-debug
description: Compare two images at aligned pixel coordinates using signed RGB differences, region statistics, or histograms. Use when locating local or global image changes, tracing differences through a multispectral imaging pipeline, or designing a controlled comparison for color mapping or detection changes.
---

# Image comparison and multispectral debugging

## Measure corresponding pixels

Label the baseline A and the candidate B. Report signed channel differences as B − A. Use [compare_rgb.py](scripts/compare_rgb.py) for a point, a rectangular region, or the full shared coordinate range. It requires Pillow and NumPy. Run it from the skill directory or pass the full path to the script.

```bash
python scripts/compare_rgb.py before.png after.png --point 40 25
python scripts/compare_rgb.py before.png after.png --roi 32 16 24 24 --histograms --output comparison.json
```

Coordinates start at the top-left after EXIF orientation. Check that corresponding locations are aligned before interpreting differences. The `--overlap` option uses the common top-left rectangle for differently sized images and performs no registration. The script measures decoded 8-bit RGB without ICC conversion or alpha compositing. It excludes fully transparent pixels in either image by default. It uses the stored colors for partially transparent pixels. For appearance comparisons, prepare both images with the same color-management and compositing settings.

Report the input order, coordinates, valid pixel count, and statistic. Distinguish the difference of channel medians from the median of paired pixel differences. For a localized feature, compare its core with its immediate surroundings and a nearby background patch. For a visual difference with no supplied region, inspect the full images before choosing representative regions.

## Trace the first observable difference

Record the input, processing version, resolution, and relevant settings. Compare the same region and valid mask at each available stage. Follow the actual pipeline from acquisition or extraction through fusion, scaling, color mapping, and post-processing. When investigating detection, follow its own input, candidate mask, and component filtering stages.

- If a detail could come from one spectral component, inspect the aligned component maps and toggle one component at a time.
- If scaling is suspected, hold the color map fixed and compare the same pixels before and after scaling. Record clipping and any per-image normalization. An equal index after separate normalization may represent different input values.
- If the lookup table (LUT) is suspected, hold the table input fixed and swap only the LUT. Compare corresponding output pixels. Histograms can reveal a distribution shift but discard spatial correspondence.
- If a small feature vanishes, follow it at the same coordinates through the signal, threshold candidates, mask processing, and component filtering. Check both retained features and added false positives. Check the actual detection inputs and masks before concluding that a display change affected detection.

State the earliest stage supported by the available evidence. If only final renders are available, describe the spatial pattern and name the intermediate data needed to distinguish the remaining hypotheses.

## Design and document a controlled comparison

Keep input, alignment, mask, and unrelated settings fixed. Change one factor and record the expected result for each plausible cause. Use metrics that match the task, such as local RGB or lightness contrast for a display change and component count or area for a detection change. Inspect a region expected to improve and one where detail could be lost.

Save or report the inputs, coordinates or mask, versions, parameters, measurements, and result paths. Keep observations, causal hypotheses, and proposed checks distinguishable. If the request is for analysis, provide the evidence and a next check. If the request includes running the comparison, use the available reproducible entry point and report the measured result.
