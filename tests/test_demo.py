"""reference checks for the native index consumed by the browser."""
import unittest
from array import array

from demo.server import MISSING, parse_seed, solve
from pilot_oracle import index_outputs


def pack(shape):
    """map a visible 4x4 picture into the compiler's unusual 25-bit order."""
    result = 0
    for col in [1, 2, 3]:
        for row in range(4):
            bit = (shape >> (15 - 4 * row - col)) & 1
            result |= bit << (24 - 3 * row - (col - 1))
    for row in range(4):
        result |= ((shape >> (15 - 4 * row)) & 1) << (9 - row)
    return result


def replay(seed, edit):
    # independent reference. flip a legal point after reversing, then read
    # the target directly by coordinates, with no calls to the index decoder.
    state = []
    for _ in range(4096):
        seed = (1664525 * seed + 1013904223) & 0xffffffff
        state.append(seed >> 31)
    sites = [i for i in range(4096) if not (16 <= i % 64 < 48 and 16 <= i // 64 < 48)]
    age = 33 + edit // len(sites)

    def advance(tick, reverse):
        for y in range(tick % 2, 64, 2):
            for x in range(tick % 2, 64, 2):
                i = y * 64 + x
                j = y * 64 + (x + 1) % 64
                k, l = (i + 64) % 4096, (j + 64) % 4096
                a, b, c, d = state[i], state[j], state[k], state[l]
                if reverse:
                    a ^= b & c
                p = a ^ b ^ c ^ d
                a, b, c, d = a ^ p, b ^ p, c ^ p, d ^ p
                if not reverse:
                    a ^= b & c
                state[i], state[j], state[k], state[l] = a, b, c, d

    for t in range(1, age + 1):
        advance(t, True)
    state[sites[edit % len(sites)]] ^= 1
    for t in range(age, 0, -1):
        advance(t, False)
    return int(''.join(str(state[y * 64 + x]) for y in range(30, 34) for x in range(30, 34)), 2)


class DemoTests(unittest.TestCase):
    def test_seed_range(self):
        for number in (0, 1, 4294967294, 4294967295):
            self.assertEqual(parse_seed(str(number)), number)
        for bad in ('-1', '1.5', '', '4294967296', '12/3', '0x10', '3a', ' 5'):
            with self.assertRaises(ValueError):
                parse_seed(bad)

    def test_natural_order_edges_duplicates_and_missing(self):
        shapes = [0, *[1 << i for i in range(16)], 65535, 0x6b14]
        unrelated = 0b111 << 10 | 1 << 5 | 31
        records = array('I', [pack(i) for i in shapes] + [pack(0x6b14) | unrelated])
        first, counts = index_outputs(records)
        for i, target in enumerate(shapes):
            self.assertEqual(first[target], i)
            self.assertEqual(counts[target], 1 + (target == 0x6b14))
        self.assertEqual((first[15], counts[15]), (MISSING, 0))

    def test_native_witnesses(self):
        first, counts, elapsed_ms = solve(141)
        self.assertEqual(len(first), 65536)
        self.assertEqual(sum(counts), 1081344)
        self.assertNotIn(MISSING, first)
        self.assertGreater(elapsed_ms, 0)
        for target in (0, 0xD279, 65535):
            self.assertEqual(replay(141, first[target]), target)

    def test_same_number_of_worlds_different_patterns(self):
        from demo.server import compare
        maps = compare(70001)
        self.assertEqual(len(maps), 2*65536)
        self.assertEqual(sum(maps[:65536]), 1147)
        self.assertEqual(sum(maps[65536:]), 62252)
        target = replay(70001, 32*3072)
        self.assertEqual(maps[65536+target], 1)

    def test_abandoned_request_is_harmless(self):
        from unittest.mock import Mock
        from demo.server import Handler
        for err in (ConnectionResetError, BrokenPipeError):
            handler=Mock()
            handler.wfile.write.side_effect=err
            Handler.reply(handler, 200, b'x')
            handler.wfile.write.assert_called_once_with(b'x')
