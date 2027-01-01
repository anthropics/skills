import unittest

import numpy as np

from gif_builder import GIFBuilder


class DeduplicateFramesTests(unittest.TestCase):
    def test_compare_with_last_kept_frame_without_mutating_inputs(self):
        builder = GIFBuilder(width=4, height=3)
        frames = [np.full((3, 4, 3), value, dtype=np.uint8) for value in (0, 1, 2, 255, 0)]
        for frame in frames:
            frame.flags.writeable = False
        builder.add_frames(frames)

        self.assertEqual(builder.deduplicate_frames(threshold=0.995), 1)
        self.assertEqual(len(builder.frames), 4)
        for actual, expected in zip(builder.frames, (frames[0], *frames[2:])):
            self.assertIs(actual, expected)

    def test_float32_rounding_before_subtraction(self):
        builder = GIFBuilder(width=1, height=1)
        builder.add_frames([np.full((1, 1, 3), value) for value in (1.0, 1.0 + 1e-8)])
        self.assertEqual(builder.deduplicate_frames(threshold=1.0), 1)

    def test_reversed_stride_frames(self):
        builder = GIFBuilder(width=4, height=3)
        original = np.arange(36, dtype=np.uint8).reshape(3, 4, 3)
        flipped = original[:, ::-1, :]
        builder.add_frames([original, flipped, flipped.copy()])

        self.assertEqual(builder.deduplicate_frames(threshold=1.0), 1)
        self.assertEqual(len(builder.frames), 2)
        self.assertIs(builder.frames[0], original)
        self.assertIs(builder.frames[1], flipped)
