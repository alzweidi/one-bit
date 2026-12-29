# when two edits have the same future

these arguments apply to a closed binary square of even side $N\ge4$ with periodic boundaries. a **tick** is one layer of disjoint $2\times2$ blocks. the next layer shifts the origins by one in both coordinates. every layer uses a bijection on each block. both histories follow the same prescribed phases. the comparisons below use **all** $N^2$ cells at the same time.

## 1. count distinct futures by first returns

fix a baseline trajectory $X_t$, a finite set of permitted edits $E$ and a common deadline $T$. an edit $e=(t,i)$ toggles site $i$ just before the layer from $t$ to $t+1$. write $Y^e_s$ for the resulting trajectory and $D^e_s$ for the set of sites where it differs from $X_s$. at the instant of the edit, $D^e_t=\{i\}$.

for two edits $e=(t,i)$ and $f=(s,j)$ with $t<s\le T$,

$$
Y^e_T=Y^f_T \quad\Longleftrightarrow\quad D^e_s=\{j\}.
$$

equality propagates forward by determinism and backward by invertibility. at time $s$ the later edit differs from baseline exactly at $j$. two different edits at the same time cannot coincide at the deadline.

connect each edit to its **first later eligible singleton**. scan strictly later times and take the first $s$ with $D^e_s=\{j\}$ and $(s,j)\in E$. keep scanning past singletons at excluded sites or skipped times. if no such pair exists the edit has no successor.

within any group of equal final states, times are distinct. the equivalence above connects each member to the next in chronological order. thus each group is a chain with a single terminal edit. write $R_d$ for the number of links of lag $d$. the exact number of distinct full states is

$$
C=|E|-\sum_{d\ge1}R_d.
$$

a search capped at $L$ ticks gives $C_L=|E|-\sum_{1\le d\le L}R_d\ge C$. it is safe to keep the terminal edits of the truncated chains. every removed edit leads to a retained edit with exactly the same final state. additional equivalent representatives can survive. the number of distinct patterns on any fixed $k$-cell readout is at most $\min(C_L,2^k)$. predicting coverage by uniform random draws adds a separate statistical assumption.

## 2. earliest return after a split

a single flip first affects just one block. if the first output has $q\ge2$ differences, all $q$ enter different blocks of the shifted partition, including across periodic seams. each affected block has at least one output difference by bijectivity. the second layer therefore leaves at least $q$ differences. a return **after splitting on the first update** needs at least three ticks. a lag-two eligible link is still possible when a singleton at the intermediate time was ineligible.

### a three-tick witness for the full rule

coordinates start at zero, with $x$ rightward and $y$ downward. encode a block as $a+2b+4c+8d$ in top-left, top-right, bottom-left, bottom-right order. the full rule in [the pilot](../archive/pilot/probe.c) has outputs

```text
0 3 1 15 7 11 9 12 8 5 2 4 10 14 13 6
```

start with just $(1,3),(1,4),(1,5),(2,2),(2,4),(5,4)$ live. use even block origins first, then odd, then even. flip $(3,2)$ at tick zero.

| elapsed ticks | entire difference set |
|---:|---|
| 0 | (3,2) |
| 1 | (2,3), (3,3) |
| 2 | (2,4), (3,4) |
| 3 | (3,4) |

a separate set-based replay gave these same differences on sides 6, 8, 10 and 12. if both edits are allowed, toggling $(3,4)$ at tick three instead yields the same future. an adjacent-only test misses the link.

### exact three-tick probability

assume a **uniform random baseline** and an independent uniform source corner. all sites and times are eligible here. for every even $N\ge6$ the full rule gives

$$
\Pr(|D_1|>1,\ |D_3|=1)=\frac{3}{4096}.
$$

the following local count explains how to check it. fix the first input word $x$ and source corner $k$. these 64 choices are equally likely. let $F$ denote the block permutation. form the difference between $F(x)$ and $F(x\oplus 2^k)$ and retain splits into $q\ge2$ corners.

* each changed corner enters a different second-layer block. all changed outputs from those blocks must land in a single third-layer block $B$, since distinct blocks cannot erase their own differences.
* try every common destination $B$. each of its four bits comes from a separate second-layer block, called a supplier. let $J$ mark the positions supplied by the $q$ affected blocks. each affected supplier must change **only** its bit sent to $B$.
* for each of the 16 possible baseline input words $y$ of $B$, require that $F(y)$ and $F(y\oplus J)$ differ at exactly one bit. compute a factor for each supplier as below.

for a supplier touching the original block, one input bit is fixed by $F(x)$. enumerate the eight completions. count the ones sending the correct baseline bit of $y$ to $B$. for an affected supplier also require that toggling the fixed bit changes just its output at the intersection with $B$. its factor is the retained count divided by eight. this conditioning applies to **every** supplier touching the original block, even one with no difference. in particular, when $B$ is the original block, all four suppliers have a fixed input bit. a fair-coin shortcut for the unchanged ones can give a wrong answer.

for every other supplier the factor is $1/2$. its entire input is uniform and its output word is uniform by bijectivity. the factors multiply because, given $x$, the other first-layer blocks independently permute uniform words, leaving independent fair bits outside $F(x)$. summing over $y,B,x,k$ and dividing by 64 gives the desired probability. distinct successful destinations cannot overlap. side four needs different geometry because the two neighbours along an axis coincide.

for the full rule only the following combinations contribute. the offset is in **cells**, relative to the first block's origin.

| first word $x$ | flipped bit $k$ | offset of $B$ | compatible words $y$ |
|---|---|---|---|
| 1 | 1 | (0, 2) | 1, 5 |
| 3 | 1 | (0, 2) | 2, 6 |
| 5, 6 | 3 for 5, 0 for 6 | (−2, 0) | 7, 10 |
| 7, 13 | 0 for 7, 3 for 13 | (−2, 0) | 0, 13 |

for each of the 12 triples $(x,k,y)$ the product is $(1/8)^2(1/2)^2=1/256$, giving $12/(64\cdot256)=3/4096$. this is an unconditional probability over the original draws. with excluded edits, count a link only if the final singleton is permitted. the [exact enumerator](../src/returns.cpp) instead loops over all $8^4$ completions around the first block and integrates outside bits.

## 3. a family with a provable delay after splitting

suppose the bottom two output bits of the block obey

$$
c'=a\oplus b\oplus d,\qquad d'=a\oplus b\oplus c.
$$

there are exactly $24^4=331{,}776$ block permutations with these outputs. each of the four lower output pairs has four possible input words. assign the four upper output pairs bijectively within each group. the linear rule also sets $a'=b\oplus c\oplus d$ and $b'=a\oplus c\oplus d$. the short rule takes those linear outputs and toggles the top-left one when both the top-right and bottom-left outputs are one. the full rule changes the bottom outputs and falls outside this family.

**bound.** for every baseline and every initial flip, the Hamming distance cannot be one at any lag from 2 through $2h-1$, where $h$ is the largest power of two at most $N/2$. in particular, any initial split remains split until at least $2h$. if the rule also has no one-to-one changes at the first tick, this excludes every positive lag below $2h$, the largest power of two at most $N$. both the short and linear rules meet that extra condition. on side 64 they exclude lags 1 through 63. this leaves open equal pictures on smaller targets.

**proof.** unroll the torus about the source. through tick $h$, the affected square of side $2t$ fits without identifying different cells modulo $N$. in the bottom row of that square at tick one, let the two difference bits be $\alpha,\beta$. they cannot both vanish by the displayed output equations.

each next layer carries this front one row down. only the upper input row of the new bottom blocks can differ. each such block therefore emits **two equal** bottom difference bits, equal to the xor of its two upper input differences. at tick two the consecutive pairs are labelled $\alpha,\beta$. on every following tick the shift replaces neighbouring pair labels by their xor, padding each end with zero. coding labels from left to right as coefficients over the binary field gives the polynomial at tick $t\ge2$

$$
(\alpha+\beta X)(1+X)^{t-2}.
$$

this polynomial is nonzero, so at least two changed cells persist to tick $h$. at $t=h$, the polynomial $(1+X)^{h-2}$ is $1+X^2+\cdots+X^{h-2}$ since $h$ is a power of two. hence either all $h$ pairs differ or every second pair differs. choose $h/2$ alternating changed pairs.

suppose the entire difference is one cell at tick $h+r$ for $1\le r<h$. run the two states back $r$ layers by the local inverse. at tick $h$ all differences must fit inside a square of side $2r$ aligned with the layer **after** tick $h$. its horizontal extent consists of $r$ pairs in this next alignment. each chosen pair straddles two of these next-alignment pairs, because the partition shifts by one. the $h/2$ chosen pairs are separated by gaps of at least two cells, including across the seam, so together they touch $h$ distinct next-alignment pairs. they cannot fit in $r<h$. this proves the bound.

**first tick.** a flip in either top input changes both bottom outputs. a lower input flip changes just one bottom output. at least one top output must also change in the latter case to exclude a singleton. within the group of inputs with lower output pair $q$, the upper input pair $u$ uniquely determines the full input. denote the permutation sending $u$ to the upper output pair by $P_q$. a lower flip moves $q$ along one edge of the two-bit square and fixes $u$. thus for every edge, the two endpoint permutations must disagree at all four inputs.

there are exactly **7,704** such rules. fix $P_{00}$ to the identity by relabelling outputs, then restore the factor 24. each neighbour $P_{01},P_{10}$ can be any of the nine derangements. for each ordered pair of choices count the permutations $P_{11}$ differing pointwise from both. a short exhaustive check is

```python
from itertools import permutations
P = list(permutations(range(4)))
def apart(a, b):
    return all(x != y for x, y in zip(a, b))
D = [p for p in P if apart(p, P[0])]
assert 24 * sum(apart(z, x) and apart(z, y)
                for x in D for y in D for z in P) == 7704
```

a simple boundary case uses the short rule on side four, starting with even origins and live cells $(1,0),(2,0),(3,0),(3,1)$. flip $(0,0)$. the distances at ticks zero through four are $1,3,9,3,1$, ending at the same flipped site. thus the bound can be sharp.

## 4. exact recurrence of the linear control on dyadic sides

for the linear rule every output is the xor of the three other inputs. on every power-of-two side $N\ge4$, **all** states recur after $N$ ticks. together with the bound this gives first singleton return exactly at lag $N$, with eligibility depending on the allowed times and sites. particular baselines can have shorter periods.

work over the binary field. let $R,S$ be the cell-by-block incidence matrices for consecutive tilings. put $A=RR^\top$ and $B=SS^\top$. each column of $R$ or $S$ has four ones and distinct columns have disjoint support. thus $A^2=B^2=0$. each layer adds its four-cell parity to every cell, so each of $I+A,I+B$ is its own inverse. for the two-layer update $T=(I+B)(I+A)$,

$$
T+T^{-1}=AB+BA.
$$

set $m=N/2$ and $k=m/2$. the products $(AB)(BA)$ and $(BA)(AB)$ vanish. since $k$ is a power of two,

$$
T^k+T^{-k}=(AB)^k+(BA)^k.
$$

let $H=R^\top S$. then $(AB)^k=R H(H^\top H)^{k-1} S^\top$. each block meets its four neighbours in the other tiling in one cell apiece. consequently $H=(I+U)(I+V)$ for commuting horizontal and vertical cyclic shifts $U,V$ on the $m\times m$ block lattice, choosing shift directions appropriately. the transpose is a translate of $H$. the middle factor is therefore a translate of $H^{2k-1}=H^{m-1}$. over the binary field $(1+X)^{m-1}=1+X+\cdots+X^{m-1}$. applying that identity on both axes gives the all-ones matrix. its translates are identical. since each cell belongs to one block per tiling, $(AB)^k$ is itself all ones, as is its transpose $(BA)^k$. their sum vanishes. hence $T^k=T^{-k}$ and $T^{2k}=I$. each $T$ advances two ticks, giving $4k=N$ ticks as claimed.

the recurrence also explains a failure mode of random occupancy estimates. for a fixed site, interventions separated by $N$ ticks and allowed at both times produce identical full futures. conversely, reduce any time gap modulo $N$. a nonzero remainder would give a forbidden earlier return. with zero remainder, both flips must be at the same site. thus the exact count is

$$
C=\bigl|\{(t\bmod N,i):(t,i)\in E\}\bigr|.
$$

for the pilot's 3,072 allowed sites on side 64 and 192 consecutive edit times this gives exactly **196,608** distinct full futures from 589,824 edits. each complete time slice contributes all 3,072. a small target can still collapse many of these into the same picture.
