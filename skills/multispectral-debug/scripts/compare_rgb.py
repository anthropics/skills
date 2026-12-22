"""Compare decoded 8-bit RGB values at common image coordinates."""

import argparse
import json
from pathlib import Path

import numpy as np
from PIL import Image, ImageOps


def read_image(path):
    with Image.open(path) as image:
        return np.asarray(ImageOps.exif_transpose(image).convert("RGBA"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image_a", type=Path)
    parser.add_argument("image_b", type=Path)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--point", nargs=2, type=int, metavar=("X", "Y"))
    selection.add_argument("--roi", nargs=4, type=int, metavar=("X", "Y", "WIDTH", "HEIGHT"))
    parser.add_argument("--overlap", action="store_true", help="Allow different dimensions and use top-left overlap.")
    parser.add_argument("--include-transparent", action="store_true")
    parser.add_argument("--histograms", action="store_true", help="Include per-channel pixel counts for RGB and signed differences.")
    parser.add_argument("--output", type=Path, help="Write JSON to a file instead of standard output.")
    args = parser.parse_args()

    try:
        a, b = (read_image(path) for path in (args.image_a, args.image_b))
    except (OSError, ValueError) as error:
        parser.error(str(error))
    a_size, b_size = a.shape[1::-1], b.shape[1::-1]
    if a_size != b_size and not args.overlap:
        parser.error(f"Image dimensions differ: A {a_size}, B {b_size}. Use --overlap to compare common coordinates.")
    width, height = map(min, zip(a_size, b_size))
    x, y, w, h = (*args.point, 1, 1) if args.point else (args.roi or (0, 0, width, height))
    if x < 0 or y < 0 or w < 1 or h < 1 or x + w > width or y + h > height:
        parser.error("Selection must lie inside the shared image bounds.")
    a, b = (image[y:y + h, x:x + w] for image in (a, b))
    valid = (a[:, :, 3] > 0) & (b[:, :, 3] > 0)
    if args.include_transparent:
        valid.fill(True)
    a, b = (image[:, :, :3][valid] for image in (a, b))
    if not len(a):
        parser.error("No eligible pixels in this selection.")
    difference = b.astype(np.int16) - a
    result = {
        "images": {"a": str(args.image_a), "b": str(args.image_b)},
        "size_a": a_size, "size_b": b_size,
        "roi_xywh": [x, y, w, h], "pixels": len(a), "selection_pixels": w * h,
        "definition": "B - A, decoded 8-bit RGB after EXIF orientation, without ICC conversion or alpha blending",
        "include_fully_transparent": args.include_transparent,
    }
    if args.point:
        result.update(rgb_a=a[0].tolist(), rgb_b=b[0].tolist(), delta_rgb=difference[0].tolist())
    else:
        result.update(
            median_rgb_a=np.median(a, axis=0).tolist(),
            median_rgb_b=np.median(b, axis=0).tolist(),
            median_pixel_delta_rgb=np.median(difference, axis=0).tolist(),
            mean_absolute_delta_rgb=np.abs(difference).mean(axis=0).tolist(),
            changed_pixels=int(np.any(difference, axis=1).sum()),
        )
    if args.histograms:
        result["histograms"] = {
            name: {"first_bin": first, "counts_rgb": [
                np.bincount(channel - first, minlength=length).tolist() for channel in samples.T
            ]}
            for name, samples, first, length in (("a", a, 0, 256), ("b", b, 0, 256),
                                                  ("delta", difference, -255, 511))
        }
    rendered = json.dumps(result, ensure_ascii=False, indent=2)
    if args.output:
        args.output.write_text(rendered + "\n", encoding="utf-8")
    else:
        print(rendered)


if __name__ == "__main__":
    main()
