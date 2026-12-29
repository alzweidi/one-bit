"""direct control comparison on dyadic tori and non-dyadic tori.

the adjoint state contains one bit per observed pixel at every possible source.
its exact return at an even age certifies that the next layer also has the
initial phase, so all subsequent readout masks repeat. ages start at one.
"""


def census(n, h):
    if n % 4 or n < 12 or h not in (4, 5):
        raise ValueError('expected a side divisible by four and a 4 × 4 or 4 × 5 readout')
    mid = n // 2
    g = [0] * (n*n)
    for j in range(4*h):
        g[(mid-2+j//4)*n+(mid-2+j%4)] = 1 << (4*h-1-j)
    initial = g[:]
    blocks = [[(a*n+b, ((a+1) % n)*n+b, a*n+(b+1) % n, ((a+1) % n)*n+(b+1) % n)
               for a in range(p, n, 2) for b in range(p, n, 2)] for p in (0, 1)]
    far = [x+n*y for y in range(n) for x in range(n)
           if not (n//4 <= x < 3*n//4 and n//4 <= y < 3*n//4)]
    near = [x+n*y for y in range(n//4, 3*n//4) for x in range(n//4, 3*n//4)
            if not (mid-2 <= x < mid+2 and mid-2 <= y < mid-2+h)]
    distant, first = set(), {}
    for age in range(1, 2*n+1):
        # each layer is symmetric. apply the last forward layer first.
        for i, j, k, l in blocks[age % 2]:
            a, b, c, d = g[i], g[j], g[k], g[l]
            g[i], g[j], g[k], g[l] = b^c^d, a^c^d, a^b^d, a^b^c
        distant.update(g[i] for i in far)
        for i in near:
            if g[i] not in first:
                first[g[i]] = age, i
        if age % 2 == 0 and g == initial:
            break
    else:
        raise AssertionError('the transposed fields and phase did not return within 2n layers')
    # only the complete distant set can rule out a distant representative.
    missing = first.keys() - distant
    if not missing:
        return age, len(distant), len(distant), None
    t, site, mask = min((*first[m], m) for m in missing)
    event = (t, site % n - mid, site // n - mid, mask)
    return age, len(distant), len(distant) + len(missing), event


def replay(n, h, age, x, y):
    """run one event forwards, accumulating parity on active tiles."""
    lit = {(x % n, y % n)}
    for phase in range(age, 0, -1):
        odd = set()
        for a, b in lit:
            origin = ((a - (a-phase) % 2) % n, (b - (b-phase) % 2) % n)
            odd.symmetric_difference_update((origin,))
        for a, b in odd:
            lit.symmetric_difference_update(((a, b), ((a+1) % n, b), (a, (b+1) % n),
                                             ((a+1) % n, (b+1) % n)))
    return sum(1 << (4*h-1-j) for j in range(4*h)
               if ((j%4-2) % n, (j//4-2) % n) in lit)


def check():
    cases = [(64, 4, (64, 1147, 1147, None)),
             (128, 5, (128, 1994, 1994, None)),
             (192, 4, (384, 1147, 1147, None)),
             (192, 5, (384, 1994, 2040, (157, -34, 33, 0xb5a59))),
             (768, 5, (1536, 1994, 2040, (637, -130, 129, 0xb5a59)))]
    print('side height period distant exterior extra')
    for n, h, expected in cases:
        result = census(n, h)
        if result != expected:
            raise AssertionError(f'side {n}, readout 4 × {h}: {result} differs from {expected}')
        period, distant, exterior, event = result
        print(n, h, period, distant, exterior, exterior-distant)
        if event:
            age, x, y, mask = event
            if replay(n, h, age, x, y) != mask:
                raise AssertionError('forward replay disagrees with the transposed mask')
            print(f'earliest exterior-only mask {mask:05X} at age {age}, signed site ({x}, {y})')


if __name__ == '__main__':
    check()
