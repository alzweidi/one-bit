# a second proof by doubling the torus

the [checker](../scripts/independent_check.py) starts from a unit impulse and computes how each layer changes the parities of its neighbouring tiles. it derives the result directly on finite tori. it reads no project data, imports no other project code and uses neither a rational generating function nor the coefficient extraction in the [first proof](linear-census.md). the original claims were known during development. this is an independent calculation within this project. external replication and peer review remain open.

## results

for the linear rule, the set of effects on a centred 4×4 patch from one distant flip stabilises at **1,147** on every power-of-two side of at least 64. allowing any source outside the patch has the same effect from that point on. the two sets differ on sides 16 and 32. on side 8 the two source regions coincide.

| side | distant effects | exterior effects |
|---:|---:|---:|
| 8 | 129 | 129 |
| 16 | 441 | 607 |
| 32 | 1,011 | 1,027 |
| 64 and all larger powers of two | 1,147 | 1,147 |

the 1,147 effects include zero. the checker forms every pairwise xor. this gives **4,096** distinct effects, exactly the set obtained by independently taking the binary span of all clipped tiles from both tilings. any number of outside edits can only add clipped tiles to the readout. thus at most two distant edits attain the full linear limit. each nonzero xor of two different masks can use two different edits. zero needs none. translating by the unedited image preserves the counts.

there is also a general bound. for any fixed positive width $w$ and height $h$, let $L$ be the smallest power of two at least $\max(2,w/2,h/2)$. then for every power-of-two side $N\ge128L$:

* the single-flip effect set for the distant region is constant as $N$ grows. it has at most $1{,}417L^3$ members.
* the exterior region has **exactly the same set**.

these are upper bounds. the program checks earlier stabilisation exactly by comparing complete sets. for square targets the single-flip count grows at most cubically in the target side, even as the available world and time budget grow without bound through powers of two and whole periods.

## reproduce it

run from the project root with python 3.10 or newer. no installed packages are needed.

```sh
python3 scripts/independent_check.py
python3 scripts/independent_check.py 4 4x5 5 5x6 6 7 8 9 10 11 12 14 16
python3 scripts/independent_check.py 32
```

the first command checks the finite closure and two-edit claim. a separate forward simulator starts with one flipped bit, uses the literal xor-of-three update, alternates phases, checks the impulse returns, and compares every resulting mask in both regions for 4×4 on sides 8 through 64. it also checks selected thin, odd, rectangular and larger targets on small tori. translation by two cells along either axis commutes with both phases. this allows the simulator to recover every source by translating the effects of the four source corners.

the [main table](../results/atlas.csv) covers sizes through 16×16. the [32×32 run](../results/stretch-32.csv) found **1,374,257** masks in both regions, stabilising from side 512. a single flip can change at most 569 of the 1,024 pixels in this stable set. this larger run took 112 seconds and peaked at 2.27 GiB rss on the m5 pro in a monitored run. these are measurements of this python calculation.

the complete 4×4 sets from the two proof programs also agreed on sides 8, 16, 32, 64, 128 and 256. this separate comparison uses both programs after the independent check.

```sh
PYTHONPATH=scripts python3 - <<'PY'
from independent_check import _levels, _compact
from linear_census import census
reference = {n: (d, o) for n, _, d, o, _ in census()}
for n, d, o in _levels(4, 4):
    assert (_compact(d, 4, 4), _compact(o, 4, 4)) == reference[n]
PY
```

each csv row gives the stable counts, first sides after which each set stays fixed, equality of the two eventual sets, maximum changed pixels for one distant edit and the general sufficient side. the search starts at $N=4L$, the smallest eligible dyadic side with $N\ge8$ and $N\ge2\max(w,h)$. the python function `stable_masks(w,h)` returns the eventual distant set with the top left cell in the most significant bit.

## definitions

work over the binary field. a board has side $N=2^b\ge8$ with periodic edges. with its centre as coordinate zero, the readout runs from $-\lfloor w/2\rfloor$ through $\lceil w/2\rceil-1$ horizontally and similarly vertically. a distant source is outside $[-N/4,N/4-1]^2$. an exterior source is anywhere outside the readout. one tick updates disjoint 2×2 tiles. the final layer has odd origins on both axes. a flip of age $t$ goes through $t$ layers starting with phase $t\bmod2$.

a tile adds the xor of its four bits to all four cells. let $q_j$ be the field of these emitted parities at layer $j$, indexed by tile origins in cell coordinates, with zeros at other sites. write $H$ for the sum of shifts by the four diagonal unit vectors. consecutive uses of one tiling are separated by the other tiling. toggling a complete tile preserves its own parity. each intervening tile meets four neighbouring tiles in one cell each. thus

$$
q_{j+1}=Hq_j+q_{j-1}.
$$

for a source $s$, let $i$ be its two within-tile coordinates in the first phase. initially $q_0$ is the unit impulse at $s-i$. use the impulse at $s-(1-i)$ for $q_{-1}$, the parity of the initial state in the other tiling. here 1 in a vector formula means $(1,1)$.

let $F_0=0$, $F_1=1$ and $F_{j+1}=HF_j+F_{j-1}$ as shift operators. let $A_t=\sum_{j=1}^t F_j$. the identity operator is a single impulse at zero. products of shifts act by cyclic convolution. then

$$
q_j=F_{j+1}q_0+F_j q_{-1},\qquad
\sum_{j=0}^{t-1}q_j=A_t q_0+(A_t+F_t)q_{-1}.
$$

the final board difference is the original impulse plus the emitted sums distributed over their four tile cells. the original impulse is absent inside the readout because only external edits are allowed.

## exact doubling identities and period

expanding the recurrence gives $F_{u+v}=F_{u+1}F_v+F_uF_{v-1}$ for $v\ge1$, as follows by induction on $v$. in characteristic two this implies

$$
F_{2t}=H F_t^2,\qquad F_{2t+1}=F_t^2+F_{t+1}^2.
$$

summing the even terms and telescoping the odd terms gives

$$
A_{2t}=H A_t^2+F_t^2,\qquad A_{2t+1}=H A_t^2+F_{t+1}^2.
$$

on a torus of side $N$, write $X,Y$ for the horizontal and vertical unit shifts. then $H=(X+X^{-1})(Y+Y^{-1})$ and $H^{N/2}=0$. repeated doubling gives $F_N=H^{N-1}=0$. for dyadic $N\ge2$, the least exponent of $H$ in the unreduced polynomial $A_N$ is $N/2-1$. indeed $A_2=H+1$, and at each doubling $HA_t^2$ has least exponent $t-1$ while $F_t^2$ has exponent $2t-2$. all higher powers vanish on the torus, leaving $A_N=H^{N/2-1}$. in each axis $(X+X^{-1})^{N/2-1}$ consists of one copy of each odd shift, since the binary binomial coefficients in that row are all one modulo two and $N\ge8$. distributing over a 2×2 tile therefore turns $A_N$ into the all-ones field. the two translated copies cancel. every impulse returns after $N$ ticks in either initial phase, hence every board does by linearity. since $N$ is even, ages $0$ through $N-1$ cover every possible age including a positive representative for zero.

## the eight children of a window

squaring a binary shift polynomial doubles its exponents. reducing the exponents modulo $2n$ afterwards gives exactly the same answer as reducing modulo $n$ first and then doubling. thus squaring the infinite-grid formula on a torus twice as wide can be computed by placing the old torus at the even-even sites and filling the rest with zeros. no infinite series or unbounded coordinates have to be stored.

for each site record three bits $(a,f,g)=(A_t,F_t,F_{t+1})$. at an even-even fine position, read the triple at its half position on the coarse board. at an odd-odd fine position, take the xor of the four surrounding coarse triples, again denoted $(a,f,g)$. mixed parities give zero. the doubling identities now give a local rule.

| fine coordinates | triple at time $2t$ | triple at time $2t+1$ |
|---|---|---|
| even, even | $(f,0,f+g)$ | $(g,f+g,0)$ |
| odd, odd | $(a,f,0)$ | $(a,0,g)$ |
| mixed | $(0,0,0)$ | $(0,0,0)$ |

track a window around $x=-s-1$ and use one more binary digit in each coordinate and in age per doubling. each window has eight children, centred at $2x+d$ for $d\in\{0,1\}^2$ and with age $2t+e$ for $e\in\{0,1\}$. the signed convention simply interprets the most significant bit as a sign bit. all possibilities on the doubled torus are covered.

for a target coordinate $p$ the output effect is

$$
\sum_{c\in\{0,1\}^2}
\left(A_t(x+p+c+i)+(A_t+F_t)(x+p+c+1-i)\right).
$$

here $i=(1+x+t)\bmod2$ componentwise. this follows by summing over the four tile origins that can feed $p$ and substituting $s=-x-1$. both $i$ and the local output are determined on the final expansion. the required window is the target enlarged by two cells at its positive ends, of size $(w+2)\times(h+2)$.

## universal finite check

for a 2×2 target the window offsets are $[-1,2]^2$. its children need only these same offsets in their parent. begin on the one-site torus at age zero with $(0,0,1)$ repeated. two expansions produce all 64 choices of location and age on side four. in the first two spatial digits the distant predicate holds exactly when the two leading bits differ on at least one axis. all subsequent digits preserve this predicate.

for each window keep all the location labels with which it occurs. a label says distant, exterior, or gives an exact inside position $x$ if it is still inside the reflected rectangle. merging identical windows by union of their labels is exact because each permitted digit triple can extend every occurrence independently. the reflected horizontal interval is $[-\lceil w/2\rceil,\lfloor w/2\rfloor-1]$, and similarly vertically. once outside it at the coarse level, all children stay outside at the finer sizes used below.

the complete mapping from windows to label sets on side 128 equals that on side 256. the checker compares all windows and all labels exactly. there are 1,449 distinct windows, including 1,417 achievable from distant sites. the transition is the same at each doubling, so every further power of two gives the identical mapping. this single closure suffices for stabilisation of each region separately.

## why the same check covers every rectangle

to produce a window for target width $w$, a sufficient parent target width is $w'=2\lceil w/4\rceil$. indeed every desired fine offset $u$ between $-\lfloor w/2\rfloor$ and $\lceil w/2\rceil+1$ uses only coarse offsets $\lfloor(u+d)/2\rfloor$ and $\lceil(u+d)/2\rceil$ for $d\in\{0,1\}$. they lie in $[-w'/2,w'/2+1]$. similarly every inside reflected coordinate has an inside parent, so exterior labels propagate without losing any information. the two axes may have different sizes.

repeat this reduction $\log_2 L$ times to reach a 2×2 parent. from its fixed set on side $N/L\ge128$, expand those same steps with all possible triples of digits. the construction depends only on the parent mapping and the requested dimensions. this proves stabilisation. each coarse window produces at most $8^{\log_2 L}=L^3$ terminal masks. the tags only restrict which masks are retained. multiplying by the number of coarse windows gives the stated bounds.

## why all exterior effects occur at a distance

at coarse side $N/L\ge128$ every window tagged exterior is also tagged distant, checked by comparing all the flags at side 128. keeping its low digits therefore gives an identical distant effect. the remaining sources have both coordinates in $[-L,L-1]$ because their reflected coarse coordinates are in $\{-1,0\}$. for any such source outside the target, reflect one axis by $x\mapsto -x-1$ or exchange axes if needed so every target pixel lies strictly to its left. these operations preserve both tilings and the distant zone.

write $E=2L$ and $n=N/E\ge64$. in the readout formula each wave is sampled at offsets $p-s+i-c$ or $p-s+(1-i)-c$ for $c\in\{0,1\}^2$. their horizontal coordinates lie in $[-E,0]$, their vertical coordinates in $[-E,E]$. by the same rounding bounds as above, after reducing by $E$ it suffices to preserve the **2×3** coarse rectangle of triples at horizontal offsets $-1,0$ and vertical offsets $-1,0,1$.

the function `_check_exterior` enumerates coarse triples at the origin and compares those restrictions against windows centred at $d$ with horizontal coordinate in $[3n/8,5n/8)$. the latter are exactly unsigned coordinates whose three **most significant** bits are 011 or 100. other spatial digits, the vertical coordinate and all time digits are free. at depth five two origin restrictions are missing. at depths six through eight none are missing, and the complete window sets in both calculations agree with their successors at depth eight. this covers all required powers of two.

choose one matching shift and time for the entire rectangle. restore the low age digits unchanged and take the new source $s'=s-Ed$. translation by $Ed$ is even, and the final age parity is unchanged, so the within-tile corner $i$ remains the same. doubling preserves the agreement for all required offsets. since $Ed_x$ lies between $3N/8$ and $5N/8$ and $|s_x|\le L\le N/8$, the new source is distant. undoing any reflections or axis exchange completes the argument.

## a lower bound on the number of edits

if the eventual controllable subspace of a square has dimension $r$, any scheme reaching all $2^r$ images with at most $k$ permitted linear flips must satisfy $(1+1{,}417L^3)^k\ge2^r$, by counting ordered choices including the option to do nothing. in particular, when $r$ grows quadratically in the side, the required worst-case edit budget grows at least on the order of the area divided by the logarithm of the side.

the [rank formula](rectangles.md) and the exact mask counts give sharper finite bounds. for $M$ masks including zero, repeated equal changes cancel in pairs. at most $k$ flips can produce at most $\sum_{j=0}^k\binom{M-1}{j}$ masks. on a 32×32 target the rank is 544. at most 0.173% of the linearly reachable images can be produced with 32 or fewer edits. thus some require at least 33. the analogous lower bounds are 4 for 8×8 and 10 for 16×16. these are lower bounds on the worst case.

```python
from math import comb
for side, count in [(8, 17237), (16, 160929), (32, 1374257)]:
    rank = side * (side + 2) // 2
    total, k = 1, 0
    while total < 2**rank:
        previous = total
        k += 1
        total += comb(count - 1, k)
    print(side, k, previous / 2**rank)
```
