"""the first witness is the earliest edit in order of age then site."""
import unittest

from scripts.coverage_scan import counts_at, MISSING


class CoverageTests(unittest.TestCase):
    def test_last_included_edit_and_first_excluded_edit(self):
        # four sites per age, three ages. index 3 belongs to age 1, 4 to age 2.
        self.assertEqual(counts_at([0, 3, 4, 11], 4, [1, 2, 3]), ([2, 1, 0], 3))

    def test_miss_and_invalid_witness(self):
        self.assertEqual(counts_at([0, MISSING], 4, [1, 2, 3]), ([1, 1, 1], None))
        with self.assertRaises(ValueError):
            counts_at([0, 12], 4, [1, 2, 3])
