"""check signed source labels, the odd final row and complete mask sets."""
import unittest

from scripts.independent_check import B, FAR, OUT, _tags
from scripts.odd_catalogue import coarse, direct, grow, terminal, triples


def label(n, x, y, width, height):
    # calculate membership in physical coordinates before reflecting the site.
    sx, sy = -x-1, -y-1
    col, row = sx + width//2, sy + height//2
    if 0 <= col < width and 0 <= row < height:
        index = (height-1-row)*width + (width-1-col)
        return 1 << (B * (2 + index))
    if -n//4 <= sx < n//4 and -n//4 <= sy < n//4:
        return OUT
    return OUT | FAR


class OddCatalogueTests(unittest.TestCase):
    def test_base_needs_all_twelve_ages(self):
        cycle = list(triples(3))
        self.assertEqual(len(cycle), 12)
        self.assertEqual(cycle[0][0][0], 4)
        self.assertEqual(cycle[6][0][0], 5)
        self.assertNotIn(cycle[0], cycle[1:])
        # keep both time digits even when the larger torus has a shorter return.
        self.assertEqual(len(list(triples(12))), 48)

    def test_signed_doubling_including_both_edges_of_the_fifth_row(self):
        for n, old_w, old_h, w, h in [(12, 2, 2, 2, 2), (24, 2, 2, 2, 4), (48, 2, 4, 4, 5)]:
            advance = _tags(w, h, old_w, old_h)
            for x in range(-n, n):
                for y in range(-n, n):
                    parent = label(n, x//2, y//2, old_w, old_h)
                    self.assertEqual(advance(parent, x%2, y%2), label(2*n, x, y, w, h),
                                     (n, x, y))

    def test_tagged_fixed_point_is_later_than_the_mask_fixed_point(self):
        start = coarse(24)
        fixed = coarse(48)
        self.assertEqual((len(start), len(fixed)), (1489, 1585))
        self.assertEqual(grow(start), fixed)
        self.assertEqual(grow(fixed), fixed)
        self.assertEqual(terminal(start), terminal(fixed))

    def test_adjacent_sizes_against_transposed_layers(self):
        for n, counts in [(48, (1836, 1912)), (96, (1994, 2040)), (192, (1994, 2040))]:
            with self.subTest(side=n):
                distant, exterior = terminal(coarse(n//4))
                self.assertEqual((distant, exterior), direct(n))
                self.assertEqual((len(distant), len(exterior)), counts)
                self.assertLess(distant, exterior)
                self.assertEqual({m for m in distant if m >> 4 == 0xb5a5}, {0xb5a5a})
                self.assertEqual({m for m in exterior if m >> 4 == 0xb5a5}, {0xb5a5a, 0xb5a59})

    def test_forward_sources_and_adjacent_ages(self):
        from scripts.check_nondyadic import replay
        for n in (96, 192):
            r = n//6
            near = (-r-2, r+1)
            far = (-2*r+2, 2*r-1)
            with self.subTest(side=n):
                self.assertEqual([replay(n, 5, t, *near) for t in range(5*r-4, 5*r-1)],
                                 [0x4c32e, 0xb5a59, 0x88874])
                self.assertEqual(replay(n, 5, 2*r+6, *far), 0xb5a5a)
                self.assertEqual(replay(n, 5, 5*r-3, near[0]-1, near[1]), 0xc4430)
                self.assertEqual(replay(n, 5, 5*r-3, near[0]+1, near[1]), 0x79544)

    def test_every_recorded_mask_is_exterior_only(self):
        from pathlib import Path
        saved = Path(__file__).resolve().parents[1] / 'results' / 'odd-masks.txt'
        distant, exterior = terminal(coarse(24))
        self.assertEqual(saved.read_text().splitlines(),
                         [f'{m:05x}' for m in sorted(exterior - distant)])

    def test_first_missing_change_before_and_at_side_96(self):
        from scripts.check_nondyadic import census
        self.assertEqual(census(48, 5), (96, 1836, 1912, (12, -4, 2, 0xd4884)))
        self.assertEqual(census(96, 5), (192, 1994, 2040, (77, -18, 17, 0xb5a59)))
