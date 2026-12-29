"""exact external-control rank of a rectangle. see docs/rectangles.md.

only integer arithmetic is needed for the formula. rank_trace instead propagates
the actual masks on the torus and computes their rank by xor elimination.
"""


def _tiles(w, h, x, y, phase):
    """number of tiles of this phase touching a nonempty rectangle."""
    return ((w + ((x-phase) & 1) + 1)//2) * ((h + ((y-phase) & 1) + 1)//2)


def dimension(w, h, x=0, y=0):
    if w < 1 or h < 1:
        raise ValueError('A nonempty rectangle is required')
    return _tiles(w,h,x,y,0) + _tiles(w,h,x,y,1) - 1


def constraints(w, h, x=0, y=0):
    """parity checks as raster masks with the top left bit most significant."""
    dimension(w,h,x,y)
    square = 3 | (3 << w)
    return [square << ((h-2-j)*w + w-2-i)
            for j in range(h-1) for i in range(w-1) if (x+i+y+j) & 1]


def finite_rank(w, h, x, y, first, steps):
    """rank when all cells outside this rectangle may flip at ages 1..steps."""
    full = dimension(w,h,x,y)
    if steps < 0 or first not in (0,1):
        raise ValueError('Invalid age or block phase')
    if steps == 0:
        return 0
    if steps == 1:
        # each straddling tile can independently supply one parity bit.
        return _tiles(w,h,x,y,first) - _inside(w,h,x,y,first)
    a = (steps-1)//2
    slack = 0
    for t in (a, a+1):
        inset = min(t, steps-1-t)
        slack += _inside(w-2*inset,h-2*inset,x+inset,y+inset,(first+t)%2)
    return full - max(0, slack-1)


def _inside(w,h,x,y,phase):
    """count whole tiles. the rectangle may have shrunk to nothing."""
    return max(0,(w-((x-phase)&1))//2) * max(0,(h-((y-phase)&1))//2)


def rank_trace(n, w, h, x, y, first, steps):
    """direct simulation, using one integer mask per cell. includes both seams."""
    if n % 2 or min(w,h) < 1 or max(w,h) > n-2:
        raise ValueError('An even torus with at least two spare rows and columns is required')
    board = [0]*(n*n)
    for j in range(h):
        for i in range(w):
            board[(y+j)%n*n + (x+i)%n] = 1 << (w*h-1-j*w-i)
    external = [i for i,v in enumerate(board) if not v]
    pivots = {}
    ranks = [0]
    for t in range(steps):
        phase = (first+t) % 2
        for j in range(phase,n,2):
            for i in range(phase,n,2):
                a, b = j*n+i, j*n+(i+1)%n
                c, d = (a+n)%(n*n), (b+n)%(n*n)
                flip = board[a]^board[b]^board[c]^board[d]
                for k in (a,b,c,d):
                    board[k] ^= flip
        for i in external:
            v = board[i]
            while v:
                j = v.bit_length()
                if j not in pivots:
                    pivots[j] = v
                    break
                v ^= pivots[j]
        ranks.append(len(pivots))
    return ranks
