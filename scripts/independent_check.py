"""finite-torus check by doubling local windows of emitted tile parities.

this module reads no data and imports no project code. see docs/independent-check.md.
"""
from functools import lru_cache
from itertools import product


def _transitions(width, height, old_w, old_h):
    """split one parity window into eight windows on a torus twice as wide."""
    left, top = width // 2, height // 2
    stride = width + 2
    plans = []
    for dx, dy in product(range(2), repeat=2):
        even, odd = [], []
        for row, col in product(range(height + 2), range(stride)):
            x, y = col - left + dx, row - top + dy
            target = row * stride + col
            source = (y // 2 + old_h//2) * (old_w+2) + x // 2 + old_w//2
            if x % 2 == y % 2:
                edge = x % 2
                if not (0 <= x//2 + old_w//2 < old_w+2-edge
                        and 0 <= y//2 + old_h//2 < old_h+2-edge):
                    raise AssertionError("Insufficient parent neighbourhood")
                (odd if edge else even).append((target, source))
        plans.append((dx, dy, even, odd))

    old_stride = old_w + 2

    def children(window):
        # bits 0, 1, 2 are A(t), F(t), F(t+1) at a single site.
        for dx, dy, even, odd in plans:
            lo, hi = bytearray(stride * (height+2)), bytearray(stride * (height+2))
            for dest, src in even:
                u = window[src]
                s = ((u >> 1) ^ u) & 2
                lo[dest] = ((u >> 1) & 1) | (s << 1)
                hi[dest] = ((u >> 2) & 1) | s
            for dest, src in odd:
                u = (window[src] ^ window[src+1] ^
                     window[src+old_stride] ^ window[src+old_stride+1])
                lo[dest] = u & 3
                hi[dest] = u & 5
            yield dx, dy, 0, bytes(lo)
            yield dx, dy, 1, bytes(hi)
    return children


# each tag gets one bit per coarse N in 4, 8, 16, 32, 64, 128.
SIZES = (4, 8, 16, 32, 64, 128)
B = len(SIZES)
FAR, OUT = 1, 1 << B
BOTH = (1 << (2*B)) - 1


def _tag(x, y, width, height):
    """x and y are signed negative source coordinates minus one."""
    col, row = x + (width+1)//2, y + (height+1)//2
    if 0 <= col < width and 0 <= row < height:
        return 1 << (B * (2 + row * width + col))
    return OUT


def _tags(width, height, old_w, old_h):
    @lru_cache(maxsize=None)
    def advance(labels, dx, dy):
        """distant and exterior stay valid. interior positions extend one digit."""
        result = labels & BOTH
        while labels > BOTH:
            index = (labels.bit_length() - 1) // B
            row, col = divmod(index - 2, old_w)
            sizes = labels >> (B * index)
            labels ^= sizes << (B * index)
            x = 2 * (col - (old_w+1)//2) + dx
            y = 2 * (row - (old_h+1)//2) + dy
            result |= sizes * _tag(x, y, width, height)
        return result
    return advance


@lru_cache(maxsize=1)
def _base():
    """verify closure for a universal four by four window on finite tori."""
    children = _transitions(2, 2, 2, 2)
    advance = _tags(2, 2, 2, 2)
    states = {}
    for sx, sy, _, parent in children(bytes([4])*16):
        for dx, dy, _, child in children(parent):
            flags = _tag(dx - 2*sx, dy - 2*sy, 2, 2)
            if sx != dx or sy != dy:
                flags |= FAR
            states[child] = states.get(child, 0) | flags

    combined = {}
    for index, size in enumerate(SIZES):
        nxt = {}
        for window, flags in states.items():
            combined[window] = combined.get(window, 0) | (flags << index)
            for dx, dy, _, child in children(window):
                nxt[child] = nxt.get(child, 0) | advance(flags, dx, dy)
        if size == 128 and (states != nxt or len(states) != 1449
                            or sum(bool(t & FAR) for t in states.values()) != 1417):
            raise AssertionError('The complete tagged sets at 128 and 256 must agree')
        states = nxt
    return combined


def _reader(width, height):
    w, h = width + 2, height + 2
    keep = sum(1 << (8 * (row*w + col))
               for row in range(2, h) for col in range(2, w))

    def readout(window, i, j):
        # align a and a xor F, then xor four adjacent origins.
        a = int.from_bytes(window, 'big')
        b = a ^ (a >> 1)
        d = (a << (8*(j*w + i))) ^ (b << (8*((1-j)*w + 1-i)))
        d ^= d << 8
        d ^= d << (8*w)
        return d & keep
    return readout


def _enlarge(states, old_w, old_h, width, height, last):
    children = _transitions(width, height, old_w, old_h)
    advance = _tags(width, height, old_w, old_h)
    readout = _reader(width, height)
    new = {}
    for window, flags in states.items():
        for dx, dy, tick, child in children(window):
            z = advance(flags, dx, dy)
            if last:
                z &= BOTH
                if not z:
                    continue
                key = readout(child, 1 ^ dx ^ tick, 1 ^ dy ^ tick)
            else:
                key = child
            new[key] = new.get(key, 0) | z
    return new


def _atlas(width, height):
    """all effects with their sizes and source predicates. see the proof."""
    if min(width, height) < 1:
        raise ValueError('A nonempty rectangle is required')
    # work backwards to find the needed parent neighbourhoods.
    sizes = [(width, height)]
    w, h = width, height
    while max(w, h) > 4:
        w, h = 2 * ((w+3)//4), 2 * ((h+3)//4)
        sizes.append((w, h))
    states = _base()
    old_w, old_h = 2, 2
    for index in reversed(range(len(sizes))):
        w, h = sizes[index]
        states = _enlarge(states, old_w, old_h, w, h, index == 0)
        old_w, old_h = w, h
    return 1 << len(sizes), states


def _levels(width, height):
    scale, masks = _atlas(width, height)
    for j, n in enumerate(SIZES):
        far = {m for m, bits in masks.items() if bits & (FAR << j)}
        outside = {m for m, bits in masks.items() if bits & (OUT << j)}
        yield n * scale, far, outside


def _compact(masks, width, height):
    """pack one mask with the top left pixel at the most significant bit."""
    out = set()
    for mask in masks:
        raw = mask.to_bytes((width+2)*(height+2), 'big')
        value = 0
        for row in range(height):
            start = row * (width + 2)
            for bit in raw[start:start + width]:
                value = 2 * value + bit
        out.add(value)
    return out


def stable_masks(w, h):
    """return eventual distant effects as row-major masks, msb first."""
    _, masks = _atlas(w, h)
    last = FAR << (B-1)
    return _compact((m for m, bits in masks.items() if bits & last), w, h)


def _forward(n, w, h):
    """directly evolve unit impulses on an n-by-n grid.

    translation by two in either direction commutes with each phase.
    this leaves four source positions and two starting phases.
    """
    far, outside = set(), set()
    ox, oy = n//2 - w//2, n//2 - h//2
    for sx, sy, start in product(range(2), repeat=3):
        board = [[0]*n for _ in range(n)]
        board[sy][sx] = 1
        for age in range(1, n+1):
            phase = (start + age - 1) % 2
            for y in range(phase, n, 2):
                row, nextrow = board[y], board[(y+1)%n]
                for x in range(phase, n, 2):
                    z = (x+1)%n
                    a, b, c, d = row[x], row[z], nextrow[x], nextrow[z]
                    row[x], row[z] = b^c^d, a^c^d
                    nextrow[x], nextrow[z] = a^b^d, a^b^c
            if phase != 1:
                continue
            for x in range(sx, n, 2):
                for y in range(sy, n, 2):
                    if ox <= x < ox+w and oy <= y < oy+h:
                        continue
                    bits = 0
                    for j in range(oy, oy+h):
                        row = board[(j+sy-y)%n]
                        for i in range(ox, ox+w):
                            bits = 2*bits + row[(i+sx-x)%n]
                    outside.add(bits)
                    if not (n//4 <= x < 3*n//4 and n//4 <= y < 3*n//4):
                        far.add(bits)
        if board[sy][sx] != 1 or sum(map(sum, board)) != 1:
            raise AssertionError('Unit impulse did not return')
    return far, outside


def _summary(w, h):
    """find the earliest permanent equality of each full set to its limit."""
    rows = iter(_levels(w, h))
    n, far, outside = next(rows)
    first_far = first_outside = n
    for n, f, o in rows:
        if f != far:
            first_far = n
        if o != outside:
            first_outside = n
        far, outside = f, o
    return (w, h, len(far), len(outside), first_far, first_outside,
            int(far == outside), max(map(int.bit_count, far)), n)


def _check_exterior():
    """cover even the exceptional near sources by shifts of distant sources."""
    # the exterior and distant tags agree at the stable coarse level.
    for labels in _base().values():
        if bool(labels & (FAR << (B-1))) != bool(labels & (OUT << (B-1))):
            raise AssertionError('Coarse regions disagree at side 128')

    children = _transitions(2, 2, 2, 2)
    start = bytes([4])*16
    origin = {start}
    # keep the unsigned horizontal coordinate for three digits only.
    prefixes = {(0, start)}
    for _ in range(3):
        prefixes = {(2*x+dx, child) for x, state in prefixes
                    for dx, _, _, child in children(state)}
        origin = {child for state in origin for dx, dy, _, child in children(state)
                  if dx == 0 and dy == 0}
    shifted = {state for x, state in prefixes if x in (3, 4)}

    def half(states):
        # offsets x in {-1,0}, y in {-1,0,1} inside the 4x4 windows.
        return {s[0:2] + s[4:6] + s[8:10] for s in states}

    for depth in range(3, 9):
        missing = half(origin) - half(shifted)
        if (depth == 5 and len(missing) != 2) or (depth >= 6 and missing):
            raise AssertionError('Unexpected half-plane restriction')
        next_origin = {child for state in origin for dx, dy, _, child in children(state)
                       if dx == 0 and dy == 0}
        next_shifted = {child for state in shifted for _, _, _, child in children(state)}
        if depth == 8 and (origin != next_origin or shifted != next_shifted):
            raise AssertionError('Half-plane state sets did not close')
        origin, shifted = next_origin, next_shifted


def _check():
    """compare complete sets against direct evolution and audit the sumset."""
    for w, h, last in [(4, 4, 64), (4, 5, 16), (5, 5, 16), (5, 6, 16),
                       (6, 5, 16), (8, 8, 16), (3, 1, 8), (1, 3, 8)]:
        for n, far, outside in _levels(w, h):
            direct_far, direct_outside = _forward(n, w, h)
            if (direct_far != _compact(far, w, h)
                    or direct_outside != _compact(outside, w, h)):
                raise AssertionError(f'Forward replay disagrees at {w}x{h} on {n}')
            if n == last:
                break
    _check_exterior()
    if _summary(4, 4) != (4, 4, 1147, 1147, 64, 64, 1, 11, 256):
        raise AssertionError('Unexpected 4x4 limit')
    masks = stable_masks(4, 4)
    pairs = {a ^ b for a in masks for b in masks}
    # independently generate the span of whole tile intersections.
    span = {0}
    for phase in (0, 1):
        for i, j in product(range(-phase, 4, 2), repeat=2):
            block = sum(1 << (15 - 4*y - x) for x, y in product((i,i+1),(j,j+1))
                        if 0 <= x < 4 and 0 <= y < 4)
            span |= {a ^ block for a in span}
    if 0 not in masks or pairs != span or len(pairs) != 4096:
        raise AssertionError('Two edits failed to saturate the tile span')
    print('Direct forward sets match. Coarse closure at side 128 verified.')
    print('4x4 stable from side 64. One edit reaches 1147, up to two reach 4096.')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='*', help='Square side or WIDTHxHEIGHT. Omit for tests.')
    args = parser.parse_args()
    if not args.targets:
        _check()
    else:
        print('width,height,distant,exterior,distant_from,exterior_from,sets_equal,max_changed,bound_side')
        for target in args.targets:
            try:
                w, h = (map(int, target.split('x')) if 'x' in target
                        else (int(target), int(target)))
                if min(w, h) < 1:
                    raise ValueError
            except ValueError:
                parser.error(f'Invalid size {target}')
            print(*_summary(w, h), sep=',', flush=True)
