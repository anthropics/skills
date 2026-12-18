#!/usr/bin/env python3
"""Regression tests for GIFBuilder frame handling.

Run directly: python test_gif_builder.py
Also collectable by pytest.
"""

import numpy as np
from PIL import Image

from gif_builder import GIFBuilder


def rgba_frame(color=(255, 0, 0, 255), size=4):
    return np.tile(np.array(color, dtype=np.uint8), (size, size, 1))


def test_rgba_numpy_frames_survive_global_palette():
    builder = GIFBuilder(width=4, height=4, fps=10)
    builder.add_frame(rgba_frame())
    builder.add_frame(rgba_frame((0, 0, 255, 255)))
    assert [frame.shape for frame in builder.frames] == [(4, 4, 3), (4, 4, 3)]
    optimized = builder.optimize_colors(num_colors=8, use_global_palette=True)
    assert [frame.shape for frame in optimized] == [(4, 4, 3), (4, 4, 3)]
    assert optimized[0][0, 0, 0] > 200
    assert optimized[1][0, 0, 2] > 200


def test_grayscale_numpy_frames_survive_global_palette():
    builder = GIFBuilder(width=4, height=4, fps=10)
    builder.add_frame(np.full((4, 4), 128, dtype=np.uint8))
    builder.add_frame(np.full((4, 4, 1), 64, dtype=np.uint8))
    assert [frame.shape for frame in builder.frames] == [(4, 4, 3), (4, 4, 3)]
    optimized = builder.optimize_colors(num_colors=8, use_global_palette=True)
    assert [frame.shape for frame in optimized] == [(4, 4, 3), (4, 4, 3)]
    for frame in optimized:
        assert frame[0, 0, 0] == frame[0, 0, 1] == frame[0, 0, 2]


def test_mixed_pil_and_rgba_numpy_frames():
    builder = GIFBuilder(width=4, height=4, fps=10)
    builder.add_frame(Image.new("RGB", (4, 4), (0, 255, 0)))
    builder.add_frame(rgba_frame())
    optimized = builder.optimize_colors(num_colors=8, use_global_palette=True)
    assert [frame.shape for frame in optimized] == [(4, 4, 3), (4, 4, 3)]


def test_rgb_numpy_frame_is_unchanged():
    frame = np.arange(4 * 4 * 3, dtype=np.uint8).reshape(4, 4, 3)
    builder = GIFBuilder(width=4, height=4, fps=10)
    builder.add_frame(frame)
    assert np.array_equal(builder.frames[0], frame)


def test_rgba_numpy_frame_is_resized_as_rgb():
    builder = GIFBuilder(width=4, height=4, fps=10)
    builder.add_frame(rgba_frame(size=2))
    assert builder.frames[0].shape == (4, 4, 3)


if __name__ == "__main__":
    tests = [
        test_rgba_numpy_frames_survive_global_palette,
        test_grayscale_numpy_frames_survive_global_palette,
        test_mixed_pil_and_rgba_numpy_frames,
        test_rgb_numpy_frame_is_unchanged,
        test_rgba_numpy_frame_is_resized_as_rgb,
    ]
    for test in tests:
        test()
        print(f"ok {test.__name__}")
    print(f"{len(tests)} tests passed")
