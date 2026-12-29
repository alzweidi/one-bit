# exact control of a rectangle in a finite time

this argument concerns the linear one bit rule. it gives the complete set of changes obtainable by choosing any number of outside edits, and the dimension of that set at each deadline. it requires no large-grid enumeration or period claim.

## the result

on a wrapping grid with even side $N$, fix a nonempty axis-aligned rectangle $F$ of width $w$ and height $h$, both at most $N-2$. a tile is a $2\times2$ block. one layer adds the xor of all four cells of each tile to each of its cells. the two tilings have origins of parity $(0,0)$ and $(1,1)$ and alternate. we may flip any subset of cells **outside** $F$ at each age $1,\ldots,L$ before a common deadline. multiple sites at one age are allowed. the unedited history is fixed.

let $b_0,b_1$ be the numbers of tiles of the two phases touching $F$. define

$$
D=b_0+b_1-1.
$$

**theorem.** once $L\ge\min(w,h)+2$, exactly $2^D$ different pictures can be obtained in $F$. a change is possible precisely when it has even parity on every internal $2\times2$ square whose origin has opposite horizontal and vertical parities. the statement remains true for any consecutive $L+1$ ages, even when the youngest edit is much earlier. the formula also works when $N$ is not a power of two.

for a smaller rectangular readout $R$ contained in the forbidden rectangle $F$, the same conclusion uses $D$ computed for $R$, with the sufficient time bound still computed for $F$. this is the case relevant to the demo. more generally an arbitrary set of observed cells has dimension equal to its total number of touching tiles from both phases minus the number of connected components of the incidence graph defined below.

if $x,y$ are the rectangle's top-left coordinates and $p=0,1$, then

$$
b_p=\left\lceil\frac{w+((x-p)\bmod 2)}{2}\right\rceil
    \left\lceil\frac{h+((y-p)\bmod 2)}{2}\right\rceil .
$$

for the centred $2m$ by $2m$ square with equal coordinate parities, $D=2m(m+1)$. a square of side $2m+1$ has $D=2(m+1)^2-1$. the alignment matters. the two 4×4 alignments have dimensions 12 and 11.

## the tile space and its checks

each layer changes the grid by a sum of whole tiles. external edits have no direct contribution on the readout. every possible change therefore belongs to the span of the two families of tile intersections with the readout.

make one vertex for each tile that meets the rectangle, distinguishing phases. each cell in the rectangle gives an edge joining its two tiles. horizontally or vertically adjacent cells share some tile, so the graph is connected. assign a bit to each vertex and give each edge the xor of the bits on its ends. the kernel consists of constant assignments, proving that the tile span has dimension $D$. dually, vertex sums of edge bits can be chosen arbitrarily subject to equal totals on the two phases. this follows either by rank or by eliminating leaves of a spanning tree.

every internal square whose two origin parities differ meets any tile in zero or two cells. its parity is conserved. these checks have distinct leading pixels in raster order and are independent. their number is $wh-D$, by counting the opposite-parity sites of the $(w-1)\times(h-1)$ array of origins or substituting in the formula for $b_p$. hence they describe the whole tile span.

## exact rank at short deadlines

count time backwards from the deadline. let $p_i=(p_0+i)\bmod 2$ with $p_0$ the last forward tiling. let $r_i=\min(i,L-1-i)$. write $c_i$ for the number of **whole** tiles of phase $p_i$ contained in $F$ after removing $r_i$ layers of cells from all four edges. an empty interior contributes zero.

for $L\ge2$, take $j=\lfloor(L-1)/2\rfloor$. the dimension on the whole forbidden rectangle is exactly

$$
D_L=D-\max(0,c_j+c_{j+1}-1).
$$

for $L=0$ the rank is zero. for $L=1$ it is the number of tiles of the last phase that straddle the boundary, since those disjoint tiles each supply one freely chosen bit. this short-deadline formula uses ages starting at one and the whole forbidden rectangle as readout.

### proof by invisible linear tests

a test is a binary vector $v_0$ supported on $F$, paired with a change by summing coordinate products modulo two. pull the test backwards through the layers. each layer is symmetric and its own inverse. write $v_{i+1}$ for the result after applying phase $p_i$ to $v_i$. the coefficient of an edit at age $i$ is the value of $v_i$ at its site. the test annihilates every allowed edit exactly when $v_0,\ldots,v_L$ are all supported in $F$.

let $q_i$ assign the parity of $v_i$ to each tile of phase $p_i$. it is also that tile's parity on $v_{i+1}$, since adding the same bit four times preserves parity. the change from $v_i$ to $v_{i+1}$ adds $q_i$ on whole tiles, so a test invisible outside $F$ has $q_i$ supported only on tiles wholly inside $F$. the two adjacent phases give the recurrence

$$
q_{i+1}=q_{i-1}+K q_i \qquad (1\le i\le L-2),
$$

where $K$ xors the four neighbouring tile values from origins offset by $(\pm1,\pm1)$. indeed $q_{i-1}$ already records the other phase's tile sums on $v_i$. each neighbouring tile contributes to exactly one cell of a receiving tile.

**boundary removal.** for each $s\ge0$, all $q_i$ with $s\le i\le L-1-s$ are supported on tiles wholly inside the $s$-cell inset of $F$. the case $s=0$ was just proved. for the induction step, take an interior time in that interval. if a possible tile column starts on the left edge of the current inset, the column of the other phase starting one cell to its left is forbidden at both neighbouring times. the recurrence there says that successive tile values along the left edge have xor zero. the second supplier column further left is outside the inset too. the allowed column must therefore be constant all the way around the torus. it has a zero because at least two rows are outside the rectangle. the other three edges follow by symmetry. if the tiling has no tile on an edge, that edge is already clear. two spare rows and columns avoid identifications across the periodic seam.

**converse.** at the middle time $j+1$, consider $v_{j+1}$ supported in $F$. its two sets of tile sums are exactly $q_j$ and $q_{j+1}$. choose these freely within the required insets subject to equal totals. the connected graph argument realises every such pair. the recurrence in either direction extends the pair outwards. one step of $K$ enlarges the support by at most one cell on each edge. for even $L$ both middle insets coincide. for odd $L$ the left neighbour of the central time has the same inset as the right neighbour. in either case the recurrence respects every required inset on the way out. applying the corresponding whole tiles forward and backward keeps every $v_i$ inside $F$. thus the conditions on the middle pair suffice.

the freedom in the pair is $\max(0,c_j+c_{j+1}-1)$. the kernel of the tile-sum map on $F$ has dimension $wh-D$. adding these gives the dimension of invisible tests, whose codimension is the claimed rank $D_L$.

at $L=\min(w,h)+2$ both middle insets have no whole tiles. an invisible test then has both phases' tile sums zero and is fixed by every layer. this remains true for later deadlines. for a shifted interval of $L+1$ consecutive permissible ages, start the argument at the youngest age, where an invisible test must already be supported on $F$. it must be fixed throughout and hence back to the actual deadline as well. finally, full attainment of the tile span on $F$ projects onto the span of the restricted tiles on any subset.

## reproduction and boundaries

the [integer formula](../scripts/rectangles.py) uses constant many arithmetic operations. run the [rank tests](../tests/test_rectangles.py) with the following command.

    python3 -m unittest discover -s tests -p test_rectangles.py -v

the tests compare exact elimination of simulated responses at every age through the sufficient bound plus one in 960 combinations of sizes, seams, alignments and phases. they also check the 32×32 forbidden square on the actual 64×64 demo board. for a 4×8 rectangle with initial phase zero at the origin, ranks at deadlines zero through seven are 0, 0, 12, 12, 20, 20, 22, 22. thus the general sufficient bound of six steps can be sharp.

this proof assumes simultaneous edits are allowed. it does not give the minimum number of flips for each individual drawing, nor does it apply to the nonlinear gate.
