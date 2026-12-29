"""independent exact audit by conditioning on each possible receiving tile.

coordinates are relative to the first tile's nw corner. work backwards from
each final four-bit input. no C++ quadrant or destination-index formulas used.
"""
from fractions import Fraction
from math import prod

CORNERS = ((0, 0), (1, 0), (0, 1), (1, 1))
ORIGINS = ((0, 0), (-2, 0), (2, 0), (0, -2), (0, 2))


def factors(table):
    rule = [int(x,16) for x in table]
    assert sorted(rule) == list(range(16))
    # count the background choices in one shifted tile consistent with
    # a prescribed bit coming out and a prescribed entire difference.
    counts = {}
    for inp in range(4):
        for out in range(4):
            for value in (0, 1):
                for changed in (0, 1):
                    ns = [0, 0]
                    for word, baseline in enumerate(rule):
                        if (word >> inp) & 1 != value:
                            continue
                        if baseline ^ rule[word ^ (changed << inp)] == changed << out:
                            ns[(baseline >> out) & 1] += 1
                    counts[inp, out, value, changed] = ns
    total = 0
    for state, initial in enumerate(rule):
        for bit in range(4):
            diff = initial ^ rule[state ^ (1 << bit)]
            if diff.bit_count() < 2:
                continue
            for ox, oy in ORIGINS:
                weights, delta = [], 0
                for k,(dx,dy) in enumerate(CORNERS):
                    x,y = ox+dx, oy+dy
                    # shifted 2x2 tiles begin on odd coordinates.
                    tx,ty = x - ((x+1)%2), y - ((y+1)%2)
                    if abs(tx)!=1 or abs(ty)!=1:
                        # fully independent exterior bit, fair under any permutation.
                        weights.append([4,4])
                        continue
                    cx,cy = max(tx,0),max(ty,0)
                    cell = CORNERS.index((cx,cy))
                    entry = CORNERS.index((cx-tx,cy-ty))
                    exit_bit = CORNERS.index((x-tx,y-ty))
                    changed = (diff >> cell) & 1
                    delta |= changed << k
                    weights.append(counts[entry, exit_bit, (initial >> cell)&1, changed])
                if delta.bit_count() != diff.bit_count():
                    continue
                for word in range(16):
                    if (rule[word] ^ rule[word ^ delta]).bit_count() == 1:
                        total += prod(pair[(word>>k)&1] for k,pair in enumerate(weights))
    return Fraction(total, 64 * 8**4)
