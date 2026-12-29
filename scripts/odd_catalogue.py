"""check the proposed 46-mask gap on the family 96 × 2^k by window doubling.

the fixed point here is a finite python calculation, separate from the lean
proof that one specific mask is missing.
"""
from collections import defaultdict

if __package__:
    from .independent_check import FAR, OUT, _compact, _enlarge, _tag
else:
    from independent_check import FAR, OUT, _compact, _enlarge, _tag


def triples(n):
    """emit (a, f, g) packed into three bits, starting at age zero.

    twelve ages suffice on side three. each doubling sends age t to 2t
    and 2t+1, so use 4n even when a shorter period would do.
    """
    r = range(n)
    unit = [[int(x == y == 0) for x in r] for y in r]
    zero = [[0]*n for _ in r]
    a, f, g = zero, zero, unit
    for _ in range(4*n):
        yield [bytes(a[y][x] + 2*f[y][x] + 4*g[y][x] for x in r) for y in r]
        a = [[a[y][x] ^ g[y][x] for x in r] for y in r]
        f, g = g, [[f[y][x] ^ g[y-1][x-1] ^ g[y-1][(x+1) % n]
                    ^ g[(y+1) % n][x-1] ^ g[(y+1) % n][(x+1) % n]
                    for x in r] for y in r]
    if (a, f, g) != (zero, zero, unit):
        raise AssertionError(f'the three fields did not return on side {n}')


def coarse(n):
    """record every four-by-four window and the union of its source labels."""
    if n < 4 or n % 4:
        raise ValueError('the quarter side must be a positive integer')
    # (x, y) is the reflection (-sx-1, -sy-1) of the signed source.
    signed = range(-n//2, n//2)
    sites = []
    for y in signed:
        for x in signed:
            flags = _tag(x, y, 2, 2)
            if not (-n//4 <= x < n//4 and -n//4 <= y < n//4):
                flags |= FAR
            sites.append((x, y, flags))
    states = defaultdict(int)
    for field in triples(n):
        # cache the four-byte row at each centre. signed indices wrap at zero.
        rows = []
        for row in field:
            padded = row[-1:] + row + row[:2]
            rows.append([padded[i:i+4] for i in range(n)])
        for x, y, flags in sites:
            window = rows[y-1][x] + rows[y][x] + rows[y+1][x] + rows[y+2][x]
            states[window] |= flags
    return dict(states)


def grow(states):
    return _enlarge(states, 2, 2, 2, 2, False)


def terminal(states):
    # keep a 2 × 4 intermediate readout. its two extra rows of triples
    # allow the fifth row to be read after the second doubling.
    middle = _enlarge(states, 2, 2, 2, 4, False)
    masks = _enlarge(middle, 2, 4, 4, 5, True)
    return tuple(_compact((m for m, tags in masks.items() if tags & flag), 4, 5)
                 for flag in (FAR, OUT))


def direct(n):
    """independent adjoint census over positive ages, with a phase return check."""
    if n < 12 or n % 4:
        raise ValueError('expected a side divisible by four with room for the readout')
    mid = n//2
    field = [0]*(n*n)
    for j in range(20):
        field[(mid-2+j//4)*n+mid-2+j%4] = 1 << (19-j)
    initial = field[:]
    blocks = [[(y*n+x, y*n+(x+1)%n, ((y+1)%n)*n+x, ((y+1)%n)*n+(x+1)%n)
               for y in range(p, n, 2) for x in range(p, n, 2)] for p in (0, 1)]
    far, near = [], []
    for y in range(-mid, mid):
        for x in range(-mid, mid):
            if -2 <= x < 2 and -2 <= y < 3:
                continue
            sites = near if -n//4 <= x < n//4 and -n//4 <= y < n//4 else far
            sites.append((y+mid)*n+x+mid)
    distant, nearby = set(), set()
    for age in range(1, 2*n+1):
        for i, j, k, l in blocks[age % 2]:
            a, b, c, d = field[i], field[j], field[k], field[l]
            field[i], field[j], field[k], field[l] = b^c^d, a^c^d, a^b^d, a^b^c
        distant.update(field[i] for i in far)
        nearby.update(field[i] for i in near)
    if field != initial:
        raise AssertionError(f'the twenty transposed fields did not return on side {n}')
    return distant, distant | nearby


def check():
    if len(list(triples(3))) != 12:
        raise AssertionError('expected twelve ages on side three')
    start, fixed = coarse(24), coarse(48)
    if (len(start), len(fixed)) != (1489, 1585) or grow(start) != fixed or grow(fixed) != fixed:
        raise AssertionError('the tagged windows failed the doubling check')
    if coarse(96) != fixed:
        raise AssertionError('the direct windows at side 96 disagree with the fixed point')
    print('side tagged_windows')
    for n, states in [(24, start), (48, fixed), (96, fixed)]:
        print(n, len(states))
    masks = terminal(start)
    if terminal(fixed) != masks:
        raise AssertionError('the two terminal catalogues differ')
    distant, exterior = masks
    if (len(distant), len(exterior), len(exterior - distant)) != (1994, 2040, 46):
        raise AssertionError('unexpected counts for the two exclusion zones')
    if {m for m in distant if m >> 4 == 0xb5a5} != {0xb5a5a} or 0xb5a59 not in exterior:
        raise AssertionError('unexpected fifth row after b5a5')
    print('side distant exterior extra')
    for n in (96, 192):
        if direct(n) != masks:
            raise AssertionError(f'the adjoint census disagrees on side {n}')
        print(n, len(distant), len(exterior), len(exterior - distant))


if __name__ == '__main__':
    check()
