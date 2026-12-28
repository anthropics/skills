# Image Coordinates and Resizing

Read this when code uses pixel coordinates Claude returns (bounding boxes, click points, UI elements), or needs the size Claude processes an image at.

Coordinates are pixel positions in the image Claude processes: your image after any resize, with the origin at the top left. An image within the model's limits is not resized, so coordinates match it directly. A larger one is downscaled first, so its coordinates need converting back.

| Tier | Models | Max long edge | Max visual tokens |
|---|---|---|---|
| High-resolution | Claude 4.7 and later models | 2576 px | 4784 |
| Standard | All other models | 1568 px | 1568 |

An image costs `ceil(width / 28) * ceil(height / 28)` visual tokens. Claude resizes to the largest aspect-preserving size that fits both limits, and for most photos and screenshots the token limit decides, not the edge. So compute the size rather than scaling to the edge limit: on the standard tier a 1920x1080 screenshot becomes 1456x819, not 1568x882, and a 1075x1520 scan becomes 924x1307 though both sides are under 1568.

```python
import math

def resized_size(width, height, max_edge, max_tokens):
    """The size Claude resizes an image to, before padding. When porting, keep
    Python's round(), which sends exact halves to the even neighbor, as the API does."""
    def fits(w, h):
        return (math.ceil(w / 28) * 28 <= max_edge and math.ceil(h / 28) * 28 <= max_edge
                and math.ceil(w / 28) * math.ceil(h / 28) <= max_tokens)
    if fits(width, height):
        return width, height
    if height > width:
        h, w = resized_size(height, width, max_edge, max_tokens)
        return w, h
    aspect = width / height
    lo, hi = 1, width  # lo always fits; hi never fits
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if fits(mid, max(round(mid / aspect), 1)):
            lo = mid
        else:
            hi = mid
    return lo, max(round(lo / aspect), 1)
```

- **Resize before sending (most reliable).** Send the image at the size `resized_size` returns, then use the coordinates as they are on that resized image. To mark the original, scale them as in the next bullet.
- **Or rescale what comes back.** Clamp x and y to the resized width and height, then compute `x_original = x * original_width / resized_width`, and the same for y. Use the limits of the model you called: the wrong tier silently shifts every coordinate.
- **Padding.** Claude pads every image up to a multiple of 28 on the bottom and right. The origin doesn't move; never divide by the padded size, and don't pad it yourself.
- **Ask for pixels.** Request absolute pixel coordinates in the prompt. Claude does poorly with normalized ones such as 0 to 1000; normalize in your own code.
- **Turn a silent resize into an error.** Set `"transformations": {"oversized_image": "error"}` on the image block, and an image that would be resized gets a 400 naming the size that fits.
- **Computer use and browser use.** With `computer_toolset_20260801` or `browser_toolset_20260801`, a screenshot over the limits is rejected when returned as a `tool_result`, not resized. With earlier computer tool versions, it is downscaled like any other image. Either way, resize it first, then scale coordinates back to your screen.
- **PDFs.** Pages are rasterized server-side at sizes you don't control, so coordinates can't be reliably mapped back. Rasterize pages to images yourself.

Full guide: `https://platform.claude.com/docs/en/build-with-claude/vision-coordinates.md`
