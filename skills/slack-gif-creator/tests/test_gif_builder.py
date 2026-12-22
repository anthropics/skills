import sys
from pathlib import Path

import numpy as np


CORE = Path(__file__).parents[1] / "core"
sys.path.insert(0, str(CORE))

from gif_builder import GIFBuilder  # noqa: E402


def test_global_palette_includes_unique_final_frame_color():
    builder = GIFBuilder(width=16, height=16)
    gray = np.full((16, 16, 3), [128, 128, 128], dtype=np.uint8)
    red = np.full((16, 16, 3), [255, 0, 0], dtype=np.uint8)
    builder.add_frames([gray, gray, gray, gray, gray, red])

    optimized = builder.optimize_colors(num_colors=2, use_global_palette=True)

    np.testing.assert_array_equal(optimized[-1][0, 0], [255, 0, 0])


def test_global_palette_handles_two_frames():
    builder = GIFBuilder(width=4, height=4)
    builder.add_frames(
        [
            np.zeros((4, 4, 3), dtype=np.uint8),
            np.full((4, 4, 3), 255, dtype=np.uint8),
        ]
    )

    optimized = builder.optimize_colors(num_colors=2, use_global_palette=True)

    assert len(optimized) == 2
