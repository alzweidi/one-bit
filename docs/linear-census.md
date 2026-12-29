# why 1,147 persists as the grid grows

**computer-assisted result.** for the linear rule on every square torus of side $N=2^n$ with $n\ge6$, a single flip in the distant zone produces exactly **1,147 distinct changes** to the central $4\times4$ patch over a complete period. the set of changes is the same for every such side. allowing the flip anywhere outside the patch yields exactly the same set. waiting additional periods adds nothing.

the distant zone excludes the central square of side $N/2$. a tick is one block layer. looking backwards from the deadline, use odd block origins first, then even, and alternate. a complete period means $N$ consecutive edit ages. see the [period proof](argument.md). for any given baseline, xor the changes with the unedited picture to get the possible pictures. this translation preserves the number of pictures.

the proof uses a finite calculation on sets of polynomials. run it from the repository root with `python3 scripts/linear_census.py`. it takes no input data. its stopping condition is equality of whole sets of states.

## carry 16 readout bits backwards

centre coordinates on the grid so the patch is $[-2,1]^2$ in integer cells. put a different one-hot 16-bit mask in each of its cells and zero elsewhere. the upper left is bit 15, the lower right bit zero, in row order. this matches the display.

a linear layer is symmetric as a matrix over the binary field. propagating the masks backwards through the layers therefore computes the transpose of the forward map. at each potential source cell the resulting mask gives the full effect of an edit there on the 16 target cells. we can first do this on the infinite grid, then xor all periodic copies together, because the map is linear and its partitions repeat every two cells.

group the grid into blocks with even origins. represent the four corner fields by a column vector of Laurent polynomials in $x,y$, with powers giving the **block** coordinates. the 16 mask bits are parallel copies of this construction. all polynomial arithmetic is over the binary field.

## a small common denominator

the two layers are $I+A$ and $I+B$. each adds a block's parity to its four corners. with $*$ denoting transpose and inversion of the spatial variables, one can write

$$
A=u u^*,\qquad B=v v^*,\qquad
u=(1,1,1,1)^\top,\qquad v=(1,x^{-1},y^{-1},x^{-1}y^{-1})^\top.
$$

here $v$ places the four corners of a shifted block around the origin, ordered by their positions in the even blocks. direct multiplication gives $A^2=B^2=0$ and

$$
ABA=HA,\quad BAB=HB,\quad
H=(u^*v)(v^*u)=(x+x^{-1})(y+y^{-1}).
$$

let $T$ be the two-layer update in either order. then $T+T^{-1}=AB+BA$. since $AB+BA+HI$ annihilates both $A$ and $B$ on the right, it annihilates $T+I$. multiplication by $T$ gives

$$
(T^2+HT+I)(T+I)=0.
$$

write the age as $2t+p$, with $p$ zero or one. let $g$ be the initial masks after the first $p$ layers, and choose $T$ to apply the next two layers in order. the time series for that parity is

$$
\sum_{t\ge0} T^t g\,z^t =
\frac{g+((T+(1+H)I)g)z+(T^{-1}g)z^2}{D},
\qquad D=(1+z)(1+Hz+z^2).
$$

multiplication by $D$ verifies the first three coefficients using the matrix identity above. it makes all higher coefficients vanish. this is the formula in `initial`.

## extract one binary digit at a time

each state carries a numerator $P$. the denominator is always $D$. for a triple $e$ of bits, let $\Lambda_e$ retain the terms whose exponent triple $(i,j,t)$ equals $e$ modulo two, then subtract $e$ and divide the exponents by two. these are the eight Cartier operators. since $D(x,y,z)^2=D(x^2,y^2,z^2)$,

$$
\Lambda_e(P/D)=\Lambda_e(PD)/D.
$$

thus `children` gives the exact next numerators by multiplying by $D$ and splitting the terms eight ways. negative spatial exponents use floor division. the spatial exponents of $P$ stay bounded because this operation adds at most one in each direction before halving. time degrees stay between zero and two. only finitely many numerator states are possible.

set $M=N/2=2^k$. take $k$ steps from either initial state, reading the low bits first. the chosen bits determine a block position modulo $M$ and a time $0\le t<M$. the two age parities cover the full period. now extract the constant term in $z$ to select that time exactly. the denominator at $z=0$ is one. set $x=y=1$ to xor the spatial copies of the selected block modulo $M$. the four components are the four possible changes from its corners. this is `terminal`.

## enforce the two location restrictions

the centre of the torus is the coordinate origin. in block units the excluded central half along either axis is $[-M/4,M/4-1]$. modulo $M$ this corresponds to two equal leading binary digits. thus an edit is distant precisely when at least one axis has **unequal** leading digits. as the digits arrive low first, this is a check on the last two steps alone.

the patch itself consists of blocks with each coordinate in $\{-1,0\}$, exactly the coordinates represented by all ones or all zeros. to detect edits outside the patch, store the common spatial digit pair seen so far, or a flag once that pair has varied. a varied pair means the block is outside. this tag is included in state equality.

let $S_j$ be the set of tagged states after $j$ unrestricted steps, beginning with the two age parities. the next set is the union of all tagged children. from $S_{k-2}$, enumerate the final two steps and collect the allowed masks for both restrictions. the exact output is

| side | states before final two steps | distant masks | outside masks |
|---:|---:|---:|---:|
| 8 | 2 | 129 | 129 |
| 16 | 16 | 441 | 607 |
| 32 | 128 | 1,011 | 1,027 |
| 64 | 948 | 1,147 | 1,147 |
| 128 | 3,705 | 1,147 | 1,147 |
| 256 | 6,189 | 1,147 | 1,147 |
| 512 | 6,541 | 1,147 | 1,147 |
| 1,024 | 6,549 | 1,147 | 1,147 |

the [script](../scripts/linear_census.py) compares the actual sets of masks at every row from side 64 onwards. at side 1,024 it also finds **$S_7=S_8$** by exact equality of sorted polynomial terms and tags. the same transition therefore gives $S_j=S_7$ for every $j\ge7$. the final two steps have no further dependence on the side. this proves the result for all larger powers of two.

the [follow-up](scaling.md) covers larger patches. the [rectangle theorem](rectangles.md) treats multiple edits on even boards and both alignments. the nonlinear measurements have no comparable universal proof.

## why two flips are as powerful as a million

take the difference between the requested picture and the unedited picture, bit by bit. four small squares in this difference must each contain an even number of changed pixels. the diagrams mark the squares with X.

```text
top          bottom       left         right
.XX.         ....         ....         ....
.XX.         ....         XX..         ..XX
....         .XX.         XX..         ..XX
....         .XX.         ....         ....
```

each edit is outside the picture, so it preserves all four parities when applied. each layer adds a single common bit to the four cells in each tile. in either tiling, each marked square intersects a tile in zero or two cells. every step therefore preserves each parity of the difference. it starts at zero.

these four constraints are independent. each has an outer edge cell in none of the other three. assign the other twelve bits freely, then solve for those four cells. at most $2^{12}=4,096$ changes are possible under **any** number of external linear edits. this part requires no computation and no period assumption. there is a related general bound for an aligned $2m$ by $2m$ patch. every change is the sum of a pattern constant on each of the $m^2$ even tiles and a pattern constant on each of the $(m+1)^2$ shifted tile intersections. their intersection consists of the constant patterns by connectedness, giving dimension at most $2m(m+1)$ when the grid is at least two cells wider than the patch.

for the exact lower bound, let $U$ be the common set of 1,147 changes computed above. linearity makes two edits add by xor, even at different times. the script computes the set of **all** $a\oplus b$ for $a,b\in U$. it finds 4,096 distinct masks satisfying the four constraints. the zero mask belongs to $U$, so this also counts solutions requiring zero or one edit. for any nonzero sum the two masks are different, so they correspond to different edits that can be applied together. hence at most two edits reach the entire allowed set. the proof holds for both exclusion zones for every power-of-two side at least 64.

as a boundary check, two distant edits reach just 4,095 masks on side 16. on side 32 they already reach all 4,096 despite the smaller set of single-edit masks. one edit never changes more than 11 of the 16 pixels on the listed sides or any larger power of two. for sides at least 64, only the four corners can be changed individually.

the [independent check](../tests/test_census.py) evolves 16 masks directly on finite tori of sides 8 through 128, checks both location restrictions against the polynomial calculation, then exhausts all 65,536 masks against the four parity checks. the [table](../results/linear.csv) also records the size of each sumset. these are computer-assisted arguments open to independent review.
