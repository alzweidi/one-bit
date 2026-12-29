"""independent checks of nonlinear patch counts, boundaries and witnesses."""
import csv
import subprocess
import unittest
from array import array

PROGRAM = 'build/large_targets'
PATCHES = [(4, 4), (4, 5), (5, 5), (6, 6), (8, 8)]
SITES = [(x, y) for y in range(64) for x in range(64)
         if not (16 <= x < 48 and 16 <= y < 48)]


def run(*args):
    return subprocess.check_output([PROGRAM, *map(str, args)])


def row(*args):
    return next(csv.DictReader(run(*args).decode().splitlines()))


def crop(bits, width, height):
    # the raw file stores 64 pixels, most significant first.
    text = f'{bits:064b}'
    x, y = 4 - width // 2, 4 - height // 2
    return int(''.join(text[i * 8 + x:i * 8 + x + width] for i in range(y, y + height)), 2)


def scalar(seed, age, site):
    grid = []
    for _ in range(4096):
        seed = (1664525 * seed + 1013904223) % (2 ** 32)
        grid.append(seed >> 31)
    rule = [int(c, 16) for c in '0fd3b57869a4c21e']
    inverse = [rule.index(i) for i in range(16)]

    def step(tick, table):
        for y in range(tick % 2, 64, 2):
            for x in range(tick % 2, 64, 2):
                p, q = y * 64 + x, y * 64 + (x + 1) % 64
                r, s = (p + 64) % 4096, (q + 64) % 4096
                word = table[grid[p] + 2*grid[q] + 4*grid[r] + 8*grid[s]]
                grid[p], grid[q], grid[r], grid[s] = word & 1, word >> 1 & 1, word >> 2 & 1, word >> 3

    for t in range(1, age + 1):
        step(t, inverse)
    x, y = site
    grid[y * 64 + x] ^= 1
    for t in range(age, 0, -1):
        step(t, rule)
    return int(''.join(str(grid[y*64 + x]) for y in range(28, 36) for x in range(28, 36)), 2)


class LargeTargetTests(unittest.TestCase):
    def test_independent_readout_and_exact_projection_counts(self):
        seed = 91001
        records = array('Q', run(seed, 2, '--raw'))
        self.assertEqual(len(records), 6144)
        for i in (0, 127, 128, 3071, 3072, 6143):
            self.assertEqual(records[i], scalar(seed, 33 + i//3072, SITES[i % 3072]))
        summary = row(seed, 2)
        self.assertEqual(int(summary['duplicate_8x8_ages_33_64']), len(records) - len(set(records)))
        for width, height in PATCHES + [(1, 1), (5, 4), (7, 8), (8, 7)]:
            values = [crop(v, width, height) for v in records]
            if (width, height) in PATCHES:
                self.assertEqual(int(summary[f'distinct_{width}x{height}']), len(set(values)))
            target = values[4095]
            solution = row(seed, 2, width, height, format(target, 'x'))
            first = values.index(target)
            self.assertEqual(int(solution['hits']), values.count(target))
            self.assertEqual(int(solution['age']), 33 + first//3072)
            self.assertEqual((int(solution['x']), int(solution['y'])), SITES[first%3072])

    def test_full_index_keeps_first_equal_picture_and_marks_misses(self):
        sentinel = 0xffffffff
        first = array('I', [sentinel]) * (1 << 20)
        raw = array('Q', run(91001, 2, '--raw'))
        for i, value in enumerate(raw):
            shape = crop(value, 4, 5)
            if first[shape] == sentinel:
                first[shape] = i
        self.assertLess(len(first) - first.count(sentinel), len(raw))
        self.assertGreater(first.count(sentinel), 0)
        data = run(91001, 2, '--full-index')
        self.assertEqual(len(data), 4 * (1 << 20))
        self.assertTrue(data == first.tobytes(), '4x5 first witness, order or marker differs')

    def test_early_duplicate_boundary(self):
        records = array('Q', run(91001, 33, '--raw'))
        for span in (31, 32, 33):
            early = records[:min(32, span)*3072]
            summary = row(91001, span)
            self.assertEqual(int(summary['duplicate_8x8_ages_33_64']), len(early) - len(set(early)))
            self.assertEqual(int(summary['distinct_8x8']), len(set(records[:span*3072])))

    def test_known_miss_and_exact_live_window(self):
        summary = row(80015, 352)
        self.assertEqual(int(summary['distinct_4x4']), 65535)
        self.assertEqual(int(summary['edits']), 1081344)
        self.assertEqual(summary['complete_4x5_age'], '')
        miss = row(80015, 352, 4, 4, 'D5F7')
        self.assertEqual((miss['hits'], miss['age'], miss['x'], miss['y']), ('0','','',''))
        live = array('H', subprocess.check_output(['build/solve', '80015', '--raw']))
        raw = array('Q', run(80015, 1, '--raw'))
        self.assertEqual(list(live[:3072]), [crop(v, 4, 4) for v in raw])

    def test_invalid_range_and_out_of_patch_bits(self):
        for args in [(-1,1), (2**32,1), (1,0), (1,8193), (1,1,0,5,'0'), (1,1,9,5,'0'),
                     (1,1,5,0,'0'), (1,1,5,9,'0'), (1,1,4,5,'100000'), (1,1,8,8,'xyz'),
                     (1,1,8,8,'10000000000000000')]:
            self.assertEqual(subprocess.run([PROGRAM, *map(str,args)], capture_output=True).returncode, 2)
        self.assertIn(row(2**32-1, 1, 8, 8, 'FFFFFFFFFFFFFFFF')['hits'], {'0','1'})
