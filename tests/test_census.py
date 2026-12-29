"""compare the symbolic fixed point with a finite torus and its four checks."""
import unittest

from scripts.linear_census import census, parity_test


def direct(n):
    # grow the 16 transposed basis vectors together, without formal polynomials.
    board = [[0] * n for _ in range(n)]
    mid = n // 2 - 2
    for j in range(16):
        board[mid+j//4][mid+j%4] = 1 << (15-j)
    far, near = set(), set()
    for age in range(1, n+1):
        for y in range(age % 2, n, 2):
            a, b = board[y], board[(y+1) % n]
            for i in range(age % 2, n, 2):
                j = (i + 1) % n
                xor = a[i] ^ a[j] ^ b[i] ^ b[j]
                a[i] ^= xor
                a[j] ^= xor
                b[i] ^= xor
                b[j] ^= xor
        for y, row in enumerate(board):
            for x, mask in enumerate(row):
                if not (mid <= x < mid+4 and mid <= y < mid+4):
                    near.add(mask)
                if not (n//4 <= x < 3*n//4 and n//4 <= y < 3*n//4):
                    far.add(mask)
    return far, near


class CensusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(census())

    def test_fixed_point_and_both_exclusion_zones(self):
        self.assertEqual([(n, len(d), len(o)) for n, _, d, o, _ in self.rows[:4]],
                         [(8,129,129), (16,441,607), (32,1011,1027), (64,1147,1147)])
        self.assertEqual(self.rows[-1][0:2], (1024, 6549))
        self.assertTrue(self.rows[-1][-1])
        reference = self.rows[3][2]
        for side, _, distant, outside, _ in self.rows:
            if side <= 128:
                self.assertEqual((distant, outside), direct(side))
            if side >= 64:
                self.assertEqual(distant, reference)
                self.assertEqual(outside, reference)
            self.assertEqual(max(x.bit_count() for x in distant), 11)

    def test_two_flips_saturate_every_parity_allowed_target(self):
        possible = {x for x in range(65536) if parity_test(x)}
        self.assertEqual(len(possible), 4096)
        masks = self.rows[3][2]
        self.assertIn(0, masks)
        self.assertEqual({x for x in masks if x.bit_count()==1}, {1,8,4096,32768})
        self.assertEqual({a^b for a in masks for b in masks}, possible)
        self.assertNotIn(65535, masks)
        self.assertIn(65535, possible)
        self.assertNotIn(1 << 14, possible)

    def test_independent_doubling_matches_every_mask(self):
        from scripts.independent_check import stable_masks
        self.assertEqual(stable_masks(4,4), self.rows[3][2])

    def test_both_algorithms_agree_before_and_after_stabilisation(self):
        from scripts.independent_check import _compact, _levels
        reference = {n: (far, near) for n, _, far, near, _ in self.rows}
        levels = list(_levels(4, 4))
        self.assertEqual([n for n, _, _ in levels], [8, 16, 32, 64, 128, 256])
        for n, far, near in levels:
            with self.subTest(side=n):
                self.assertEqual(_compact(far, 4, 4), reference[n][0])
                self.assertEqual(_compact(near, 4, 4), reference[n][1])
