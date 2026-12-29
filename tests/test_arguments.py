"""small, independent reference calculations for docs/argument.md."""
import unittest
from collections import Counter


FULL = (0, 3, 1, 15, 7, 11, 9, 12, 8, 5, 2, 4, 10, 14, 13, 6)
SHORT = (0, 15, 13, 3, 11, 5, 7, 8, 6, 9, 10, 4, 12, 2, 1, 14)


def layer(live, side, phase, rule):
    out = set()
    for y in range(phase, side, 2):
        for x in range(phase, side, 2):
            cells = [(u % side, v % side)
                     for v in (y, y + 1) for u in (x, x + 1)]
            word = sum(1 << i for i, p in enumerate(cells) if p in live)
            out.update(p for i, p in enumerate(cells) if rule[word] >> i & 1)
    return out


def differences(live, side, rule, start, site, deadline):
    changed = live ^ {site}
    for t in range(start, deadline):
        live = layer(live, side, t % 2, rule)
        changed = layer(changed, side, t % 2, rule)
        yield changed ^ live


def chain_counts(live, side, rule, edits, deadline):
    baseline = [live]
    for t in range(deadline):
        baseline.append(layer(baseline[-1], side, t % 2, rule))
    endpoints, lags = set(), Counter()
    for t, site in edits:
        delta = {site}
        linked = False
        path = differences(baseline[t], side, rule, t, site, deadline)
        for s, delta in enumerate(path, t + 1):
            if not linked and len(delta) == 1 and (s, next(iter(delta))) in edits:
                lags[s - t] += 1
                linked = True
        # xor with the same baseline preserves equality of full endpoints.
        endpoints.add(frozenset(delta))
    return len(endpoints), lags


class ArgumentTests(unittest.TestCase):
    def test_split_then_refocus(self):
        live = {(1, 3), (1, 4), (1, 5), (2, 2), (2, 4), (5, 4)}
        for side in (6, 8):
            path = list(differences(live, side, FULL, 0, (3, 2), 3))
            self.assertEqual(path, [{(2, 3), (3, 3)}, {(2, 4), (3, 4)}, {(3, 4)}])
            edits = {(0, (3, 2)), (3, (3, 4)), (3, (3, 5))}
            self.assertEqual(chain_counts(live, side, FULL, edits, 5), (2, {3: 1}))

    def test_short_bound_is_sharp(self):
        live = {(1, 0), (2, 0), (3, 0), (3, 1)}
        path = list(differences(live, 4, SHORT, 0, (0, 0), 4))
        self.assertEqual([len(delta) for delta in path], [3, 9, 3, 1])
        self.assertEqual(path[-1], {(0, 0)})

    def test_skip_ineligible_singletons_and_count_first_links_only(self):
        # swap columns. the moving defect wraps from x=3 to x=0 at tick two.
        swap = tuple(((v & 5) << 1) | ((v & 10) >> 1) for v in range(16))
        edits = {(0, (2, 0)), (1, (2, 0)), (2, (0, 0)), (3, (1, 0))}
        self.assertEqual(chain_counts(set(), 4, swap, edits, 4), (2, {2: 1, 1: 1}))

    def test_first_return_identity(self):
        for rule in (FULL, SHORT, tuple(range(16))):
            for span in (3, 4, 5, 8):
                edits = {(t, (x, y)) for t in range(span + 1) for y in range(4)
                         for x in range(4) if (x + y + t) % 3}
                count, links = chain_counts({(1, 1)}, 4, rule, edits, span)
                self.assertEqual(count, len(edits) - sum(links.values()))

    def test_linear_4x4_readouts(self):
        # each entry is the effect of flipping this cell on the 16 observed
        # bits. propagate readout masks back using the transpose of each layer.
        # the local linear matrix has zero diagonal and ones elsewhere.
        masks = [0] * 4096
        for i in range(16):
            masks[(30 + i // 4) * 64 + 30 + i % 4] = 1 << (15 - i)
        sites = [i for i in range(4096) if not (16 <= i % 64 < 48 and 16 <= i // 64 < 48)]
        self.assertEqual(len(sites), 3072)
        readouts = set()
        initial = masks.copy()
        for age in range(1, 129):
            phase = age % 2
            for y in range(phase, 64, 2):
                for x in range(phase, 64, 2):
                    a, b = y * 64 + x, y * 64 + (x + 1) % 64
                    c, d = (a + 64) % 4096, (b + 64) % 4096
                    parity = masks[a] ^ masks[b] ^ masks[c] ^ masks[d]
                    for index in (a, b, c, d):
                        masks[index] ^= parity
            if age == 1:
                self.assertEqual(masks[29 * 64 + 29], 1 << 15)
            if age in (64, 128):
                self.assertEqual(masks, initial)
            if age >= 65:
                readouts.update(masks[i] for i in sites)
        # the seed only xors all differences with a common baseline picture.
        self.assertEqual(len(readouts), 1147)
