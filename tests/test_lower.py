"""check the cubic construction by direct tile updates on a wrapping board."""

import unittest
from itertools import product


def evolve(n, x, y, age):
    lit = {(x % n, y % n)}
    for layer in range(age, 0, -1):
        origins = {((u - (u - layer) % 2) % n, (v - (v - layer) % 2) % n)
                   for u, v in lit}
        after = set()
        for a, b in origins:
            cells = {((a + i) % n, (b + j) % n) for i, j in product(range(2), repeat=2)}
            # each output is the parity of the other three inputs.
            inputs = cells & lit
            after.update(c for c in cells if len(inputs - {c}) % 2)
        lit = after
    return lit


class CubicMasks(unittest.TestCase):
    def test_the_return_time_requires_a_dyadic_side(self):
        for n, count in [(4, 1), (6, 17), (8, 1)]:
            self.assertEqual(len(evolve(n, 0, 0, n)), count)

    def test_extreme_column(self):
        # the age parity fixes the initial tile and the last layer is odd.
        for t in range(1, 33):
            n = 4 * t + 2
            x = y = t
            lit = evolve(n, x, y, t)
            self.assertTrue(all(1 <= u <= 2*t and 1 <= v <= 2*t for u, v in lit))
            self.assertTrue({(2*t, 1), (2*t, 2*t)} <= lit)

    def test_recover_exterior_events(self):
        # n = 2s exercises the smallest guarantee in the no-wrap lemma.
        for s in (7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33):
            k, n = s // 8, 2*s
            mid = -(s // 2)
            for a, b in [*product(range(2), repeat=2), (mid, mid)]:
                seen = set()
                for i, u, v in product(range(k), repeat=3):
                    t = 2*k + i
                    x = a - t + a % 2 + 2*u
                    y = b + t + b % 2 + 2*v
                    self.assertFalse((x-a) % n < s and (y-b) % n < s)
                    lit = evolve(n, x, y, t)
                    mask = frozenset(((c-a) % n, (r-b) % n) for c, r in lit
                                     if (c-a) % n < s and (r-b) % n < s)
                    self.assertTrue(mask)
                    right = max(c for c, _ in mask)
                    rows = {r for c, r in mask if c == right}
                    self.assertEqual((right+a, min(rows)+b, max(rows)+b),
                                     (x+t, y-t+1, y+t))
                    seen.add(mask)
                self.assertEqual(len(seen), k**3)


if __name__ == '__main__':
    unittest.main()
