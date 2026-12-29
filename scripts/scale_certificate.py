"""scale-independent certificate for linear one bit. see docs/complexity.md.

a bit in a 48-bit integer is the value of a linear functional on a monomial.
run with python3 scripts/scale_certificate.py. no imports from the project.
"""
from functools import cache
from itertools import product

BOX = tuple(product(range(-2, 2), range(-2, 2), range(3)))
INDEX = {term: i for i, term in enumerate(BOX)}
DIGITS = tuple(product(range(2), repeat=3))
CROSS = tuple(product((-1, 1), repeat=2))
D = [(0, 0, s) for s in range(4)] + [(i, j, s) for i, j in CROSS for s in (1, 2)]
FINAL = sum(1 << n for n, (_, _, s) in enumerate(BOX) if s == 0)
LEFT = sum(1 << n for n, (i, _, _) in enumerate(BOX) if i <= 0)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def plans():
    # apply each cartier step to every basis vector. record the transpose.
    result = {d: [] for d in DIGITS}
    for column, (x, y, z) in enumerate(BOX):
        for i, j, t in D:
            a, b, c = x + i, y + j, z + t
            digit = a % 2, b % 2, c % 2
            row = INDEX[a // 2, b // 2, c // 2]
            result[digit].append((1 << row, 1 << column))
    return result


PLAN = plans()


@cache
def pullback(functional, digit):
    value = 0
    for row_bit, col_bit in PLAN[digit]:
        if functional & row_bit:
            value ^= col_bit
    return value


def extend(states, digits=DIGITS):
    return {pullback(f, d) for f in states for d in digits}


def verify_coefficients():
    # independently expand 1/D on small periodic grids by its time recurrence.
    # check all 48 input monomials, including negative positions and time shifts.
    for k in range(4):
        size = 1 << k
        series = [{(0, 0)}]
        for t in range(1, size):
            previous = series[-1] ^ (series[-2] if t >= 2 else set())
            current = previous ^ (series[-3] if t >= 3 else set())
            for i, j in CROSS:
                current ^= {((x+i) % size, (y+j) % size) for x, y in previous}
            series.append(current)
        for x, y, t in product(range(size), repeat=3):
            f = FINAL
            for bit in reversed(range(k)):
                digit = tuple((a >> bit) & 1 for a in (x, y, t))
                f = pullback(f, digit)
            expected = sum(1 << n for n, (a, b, c) in enumerate(BOX)
                           if t >= c and ((x-a) % size, (y-b) % size) in series[t-c])
            require(f == expected, f"Coefficient mismatch at {(k, x, y, t)}")


def layer(cells, phase):
    # xor of the three other corners, using explicit infinite cell positions.
    output = set()
    for x, y in cells:
        a = x - (x-phase) % 2
        b = y - (y-phase) % 2
        output ^= {(a+i, b+j) for i, j in product(range(2), repeat=2)} - {(x, y)}
    return output


def verify_support():
    # N = g + [tg+(1+H)g]z + [T^-1 g]z^2, per target cell.
    for x, y, odd in DIGITS:
        g = layer({(x, y)}, 1) if odd else {(x, y)}
        shifted = set()
        for i, j in CROSS:
            shifted ^= {(a+2*i, b+2*j) for a, b in g}
        forward = layer(layer(g, 1-odd), odd)
        backward = layer(layer(g, odd), 1-odd)
        for coeff in (g, forward ^ g ^ shifted, backward):
            for a, b in coeff:
                require(abs(a // 2) <= 1 and abs(b // 2) <= 1, 'Block radius')
                if x < a % 2:
                    require(a // 2 <= 0, 'Half-plane support')


def verify():
    verify_coefficients()
    verify_support()
    # the first two most significant spatial digit pairs must disagree.
    first = [(digit, pullback(FINAL, digit)) for digit in DIGITS]
    far = {pullback(f, b) for a, f in first for b in DIGITS if a[:2] != b[:2]}
    mixed = far.copy()
    # for exterior sources, detect a change in either coordinate's high bits.
    uniform = {(a[:2], pullback(f, b)) for a, f in first for b in DIGITS
               if a[:2] == b[:2]}
    print("depth  distant  mixed  tagged_constant  stable")
    for depth, expected in enumerate([(48, 48, 16), (161, 229, 32), (437, 777, 32),
                                      (961, 1369, 32), (1369, 1417, 32),
                                      (1417, 1417, 32)], start=2):
        require((len(far), len(mixed), len(uniform)) == expected, 'Unexpected size')
        continuations = [(tag, d[:2], pullback(f, d)) for tag, f in uniform for d in DIGITS]
        next_far = extend(far)
        next_mixed = extend(mixed) | {f for tag, digit, f in continuations if tag != digit}
        next_uniform = {(tag, f) for tag, digit, f in continuations if tag == digit}
        stable = (next_far, next_mixed, next_uniform) == (far, mixed, uniform)
        print(depth, len(far), len(mixed), len(uniform), stable, sep='\t')
        require(stable == (depth == 7), 'Distant fixed point')
        if depth == 7:
            require(far == mixed, 'Missing mixed source')
        far, mixed, uniform = next_far, next_mixed, next_uniform

    # translate the exceptional source to block (0,0). keep its low digits zero.
    at_origin = tuple(d for d in DIGITS if d[:2] == (0, 0))
    origin = interior = {FINAL}
    for high_x in (0, 1, 1):
        origin = extend(origin, at_origin)
        interior = extend(interior, tuple(d for d in DIGITS if d[0] == high_x))
    print("depth  origin  interior  missing_on_left  stable")
    for depth, expected in enumerate([8, 4, 0, 0, 0, 0, 0], start=3):
        missing = {f & LEFT for f in origin} - {f & LEFT for f in interior}
        require(len(missing) == expected, 'Half-plane comparison')
        next_origin = extend(origin, at_origin)
        next_interior = extend(interior)
        stable = (origin, interior) == (next_origin, next_interior)
        print(depth, len(origin), len(interior), len(missing), stable, sep='\t')
        require(stable == (depth == 9), 'Interior fixed point')
        origin, interior = next_origin, next_interior


if __name__ == '__main__':
    verify()
