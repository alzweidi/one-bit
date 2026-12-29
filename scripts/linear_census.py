"""exact 4x4 control for the linear rule on every power-of-two side >= 8.

see docs/linear-census.md. a state is a laurent polynomial with four packed
16-bit coefficients per monomial. each bit represents a target cell.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product


H = [(x, y) for x in (-1, 1) for y in (-1, 1)]
D = [(0, 0, t) for t in range(4)] + [(x, y, t) for x, y in H for t in (1, 2)]


def layer(g, phase):
    """apply one layer to finitely supported masks on the infinite grid."""
    updates = defaultdict(int)
    for (x, y), value in g.items():
        i = (x - phase) // 2 * 2 + phase
        j = (y - phase) // 2 * 2 + phase
        updates[i, j] ^= value
    out = defaultdict(int, g)
    for (x, y), value in updates.items():
        for dx, dy in product((0, 1), repeat=2):
            out[x + dx, y + dy] ^= value
    return {k: v for k, v in out.items() if v}


def pack(g):
    """a vector of four masks at every even block origin."""
    blocks = defaultdict(int)
    for (x, y), value in g.items():
        blocks[x // 2, y // 2] ^= value << (16 * (x % 2 + 2 * (y % 2)))
    return blocks


def canonical(poly):
    return tuple(sorted((x, y, t, value)
                        for (x, y, t), value in poly.items() if value))


def initial(odd):
    """form g + (T+i+H)g*z + (T^-1)g*z^2 for one of two age parities."""
    g = {(x - 2, y - 2): 1 << (15 - 4 * y - x) for y in range(4) for x in range(4)}
    if odd:
        g = layer(g, 1)
    forward = layer(layer(g, 1 - odd), odd)
    backward = layer(layer(g, odd), 1 - odd)
    numerator = defaultdict(int)
    for (x, y), value in pack(g).items():
        numerator[x, y, 0] ^= value
        numerator[x, y, 1] ^= value
        for dx, dy in H:
            numerator[x + dx, y + dy, 1] ^= value
    for (x, y), value in pack(forward).items():
        numerator[x, y, 1] ^= value
    for (x, y), value in pack(backward).items():
        numerator[x, y, 2] ^= value
    return canonical(numerator)


@lru_cache(None)
def children(poly):
    """extract one digit of each exponent, keeping denominator D unchanged."""
    out = [defaultdict(int) for _ in range(8)]
    for x, y, t, value in poly:
        for dx, dy, dt in D:
            a, b, c = x + dx, y + dy, t + dt
            index = a % 2 + 2 * (b % 2) + 4 * (c % 2)
            out[index][a // 2, b // 2, c // 2] ^= value
    return tuple(canonical(p) for p in out)


@lru_cache(None)
def terminal(poly):
    """set z=0, then fold all spatial copies together at x=y=1."""
    result = 0
    for _, _, t, value in poly:
        if t == 0:
            result ^= value
    return frozenset((result >> (16 * j)) & 65535 for j in range(4))


def extend(states):
    # tag = -1 once either spatial coordinate has nonconstant bits.
    # otherwise it is the single spatial digit pair encountered so far.
    out = set()
    for poly, tag in states:
        for index, child in enumerate(children(poly)):
            digit = index & 3
            out.add((child, digit if tag in (None, digit) else -1))
    return out


def census():
    """yield (side, prefix count, distant masks, outside masks, fixed point)."""
    states = {(initial(0), None), (initial(1), None)}
    side = 8
    while True:
        distant = set()
        for poly, _ in states:
            for a, q in enumerate(children(poly)):
                for b, r in enumerate(children(q)):
                    if (a ^ b) & 3:
                        distant.update(terminal(r))
        following = extend(states)
        outside = set()
        for poly, tag in extend(following):
            if tag == -1:
                outside.update(terminal(poly))
        fixed = following == states
        yield side, len(states), distant, outside, fixed
        if fixed:
            return
        side *= 2
        states = following


def parity_test(delta):
    """even parity on the four 2x2 squares centred along the readout edges."""
    return all((delta & q).bit_count() % 2 == 0 for q in (0x6600, 0x0066, 0x0cc0, 0x0330))


def report():
    yield 'side,prefix_states,distant,outside,max_changed,two_flips,fixed'
    reference = None
    for side, count, distant, outside, fixed in census():
        if side == 64:
            reference = distant
        pairs = {a ^ b for a in distant for b in distant}
        if side >= 64:
            if not (reference == distant == outside and len(distant) == 1147):
                raise RuntimeError('Pattern sets differ')
            if len(pairs) != 4096 or not all(map(parity_test, pairs)):
                raise RuntimeError('Two flips do not saturate the parity bound')
        maximum = max(map(int.bit_count, distant))
        yield f'{side},{count},{len(distant)},{len(outside)},{maximum},{len(pairs)},{int(fixed)}'


if __name__ == '__main__':
    for row in report():
        print(row)
