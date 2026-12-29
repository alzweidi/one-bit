# a uniform bound for rectangular pictures

**computer-assisted theorem.** fix a rectangular readout of width $w$ and height $r$ centred on the grid, with either rounding for odd sides. write $B=2^h$ for the least power of two at least $\max(w,r)/4$, with $h\ge0$. a mask records which readout pixels differ from the unedited picture at one fixed deadline. use the [linear rule and phase convention](linear-census.md), a square torus of power-of-two side $N\ge4$, and a full period of edit ages. then

1. at most $11{,}336 B^3$ distinct masks can come from a single flip outside the central square of side $N/2$, for **every** such $N$. even admitting all locations gives at most $11{,}592 B^3$ masks.
2. for all $N\ge256B$, the **set** of distant masks is the same. permitting the flip anywhere outside the readout gives exactly that same set.

the threshold is sufficient. for 4×4, the [sharper dedicated calculation](linear-census.md) already stabilises at 64. the general threshold gives 256 for 4×4, 512 for 5×5 through 8×8, and 1,024 for 9×9 through 16×16. the proof also works for a fixed rectangle placed anywhere within $[-2B,2B-1]^2$ about the origin. equal sets of changes imply equal counts of final drawings. the actual drawings depend on the baseline.

run the [certificate](../scripts/scale_certificate.py) from the repository root with `python3 scripts/scale_certificate.py`. it uses only python's standard library. its state space is independent of the picture size. the calculation is a finite exhaustive check, with the mathematical reduction below open to review.

## 1. a 48-dimensional space that works at every scale

measure cells from the grid centre and group them by even-origin blocks. each cell has two signed block coordinates and two corner bits, with the cell coordinate $2i+c$ on one axis. write $M=N/2=2^k$ blocks per side. [periodicity](argument.md) permits ages $2t+p$ with $0\le t<M$ and $p=0,1$. for each pixel, its dependence on an edit is given by its one-hot basis vector propagated through the transposed layers. a layer is symmetric, so these are ordinary layers starting with the odd tiling. one coefficient per readout pixel gives a mask.

use the [derivation in the linear census](linear-census.md). the transposed time series for each corner and each age parity has form $P/D$, where

$$
D=(1+z)(1+Hz+z^2),\qquad H=(x+x^{-1})(y+y^{-1}).
$$

here $x,y$ index blocks and $z$ indexes two-layer time. for a pixel in block $(0,0)$, the numerator has spatial exponents in $[-1,1]^2$ and time degrees 0 through 2. for the component at source corner $(c_x,c_y)$, a target pixel with horizontal corner bit less than $c_x$ has **no positive horizontal exponent**. the certificate's `verify_support` computes all four placements × both age parities using literal sets of cells and the three coefficients $g$, $Tg+(1+H)g$, $T^{-1}g$ of the numerator. translation by a whole block shifts spatial exponents. one consequence is important later. when the source block is $(0,0)$ and the target pixel lies strictly left of the source cell, its numerator component has horizontal exponents at most zero. a target in a negative block gets this from the radius bound alone.

a digit step for $d\in\{0,1\}^3$ maps $P$ to $L_d P=\Lambda_d(PD)$, where $\Lambda_d$ selects exponents of parity $d$, subtracts $d$ and halves the result. as $D^2=D(x^2,y^2,z^2)$, this extracts one low digit from each coordinate while retaining denominator $D$. after $k$ steps the terminal functional $F$ sums coefficients of time degree zero over all spatial coordinates modulo two. this reads exactly the chosen time and folds the spatial copies on the torus. the time is not folded.

suppose $k\ge h$. the initial target lies in block coordinates $[-B,B-1]^2$, so each numerator's spatial bounds are $[-B-1,B]$. in $h$ digit steps the cumulative offsets from the denominators are between $-(B-1)$ and $B-1$. the net operation in either spatial coordinate takes the floor after division by $B$, even on negative exponents. thus the reduced exponents lie in $[-2,1]$. each step preserves time degrees 0 through 2. all remaining digit steps act on the same space

$$
V=\operatorname{span}\{x^i y^j z^s:-2\le i,j\le1,\quad 0\le s\le2\}.
$$

this space has dimension 48 and is closed under all eight $L_d$. the bounds follow from adding a spatial exponent of at most one in magnitude before halving, and at most three to the time degree.

## 2. read the remaining digits in reverse order

instead of keeping a numerator for each pixel, keep a linear functional on $V$, encoded by its values on the 48 monomials. start at $F$ and replace $f$ by $f\circ L_d$ as each **most significant** digit triple arrives. this reverses the low-digit order used on polynomials. for example, the digits $d_1,d_0$ in high-to-low order yield $F\circ L_{d_1}\circ L_{d_0}$. all pixels of the same target share this high-digit functional. the program independently checks it against direct series expansion on block sides 1, 2, 4 and 8 for every monomial, location and admissible time.

let $\ell=k-h$. when $\ell\ge2$ the two leading spatial digits decide whether a flip is distant. the excluded central half corresponds to leading digits 00 or 11 on **each** axis. a distant source therefore has different first and second spatial digit pairs. keep three sets at each depth.

* distant functionals have passed that first-two-digit test.
* mixed functionals have seen at least two different spatial digit pairs anywhere in the prefix.
* constant prefixes retain the common spatial digit pair as a tag alongside the functional. they become mixed on the first change.

every time digit is free. after the first two digits, all eight extensions remain distant for a distant prefix. the certificate computes the following exact set sizes.

| high digits | distant | mixed | tagged constant |
|---:|---:|---:|---:|
| 2 | 48 | 48 | 16 |
| 3 | 161 | 229 | 32 |
| 4 | 437 | 777 | 32 |
| 5 | 961 | 1,369 | 32 |
| 6 | 1,369 | 1,417 | 32 |
| 7 | 1,417 | 1,417 | 32 |

at depth 7, the distant and mixed **sets** agree, and all three sets equal their respective successors. equal sets have equal children, so these equalities hold forever. this yields the first stabilisation claim because the $h$ low digits are unrestricted and independent of the high digits. a single edit is specified for mask purposes by one of at most $1,417$ distant functionals, $B^3$ low triples of block positions and time, four source corners and two age parities. their product is $11{,}336 B^3$. without a distance restriction, at most 32 extra functionals give $11{,}592 B^3$. when $k<h+2$, the trivial count $N^3<(8B)^3$ is smaller than either bound.

## 3. the extra nearby sources

for $N\ge256B$ the high depth is at least 7. every mixed prefix already has an equivalent distant functional. a constant prefix has both high block coordinates either zero or all ones, so the source block $(u,v)$ lies in $[-B,B-1]^2$ in signed coordinates. these are the only remaining cases.

suppose that the source cell is outside the rectangle. by exchanging axes or reflecting an axis by $x\mapsto -x-1$, arrange that every target pixel lies strictly to its left. both operations preserve the two tilings and the distant zone. translate by whole blocks to put this source in block $(0,0)$. the target now lies in blocks $[-2B+1,2B-1]^2$.

use **one more** low digit, so the low scale is $2B$. by the same bounds as before the reduced numerator belongs to $V$. its horizontal exponents are at most zero by the half-plane support check and the floor rule. thus only 36 of the monomials can affect this case. with $\ell'=k-h-1\ge6$ high digits, compare two sets of functionals.

* origin prefixes have every high spatial digit equal to zero, and time digits free.
* interior prefixes have first three horizontal digits 011. all other digits are free.

restrict both sets to those 36 monomials. the last column counts distinct origin restrictions absent among the interior restrictions.

| high digits | origin | interior | missing restrictions |
|---:|---:|---:|---:|
| 3 | 8 | 19 | 8 |
| 4 | 8 | 61 | 4 |
| 5 | 8 | 189 | 0 |
| 6 | 8 | 543 | 0 |
| 7 | 8 | 1,171 | 0 |
| 8 | 8 | 1,405 | 0 |
| 9 | 8 | 1,417 | 0 |

both unrestricted functional sets in this second calculation equal their successors at depth 9. thus at each required depth, every origin functional has at least one interior functional matching it simultaneously on the entire relevant subspace. it gives the same effect on **all pixels simultaneously**. keep the low digits, corner and age parity fixed, and use this matched high prefix. its horizontal block coordinate lies in $[3M/8,M/2)$. undoing the translation adds $u$, whose magnitude is at most $B\le M/8$. the result lies in $[M/4,3M/4)$ and is distant. undo any reflection or axis exchange. this proves equality of the exterior and distant mask sets.

## 4. interpretation

for a square of side $L$, a single linear edit has $O(L^3)$ possible effects uniformly in the side of the torus. at most $j$ linear edits can therefore reach at most $(1+11{,}336B^3)^j$ distant masks by superposition, including the option to skip a flip. if the reachable linear span has dimension $d$, filling that span requires at least $d/\log_2(1+11{,}336 B^3)$ edits in the worst case. for $N\ge256 B$, the [rectangle theorem](rectangles.md) applies to the central forbidden square of side $N/2$ over the full period. it gives quadratic rank in $L$. thus at least one reachable drawing needs $\Omega(L^2/\log L)$ flips as $L$ grows. the count is an upper bound and can be loose.

the construction uses standard ideas from [automatic spacetime diagrams](https://arxiv.org/abs/2207.13062) and [linear cellular automata](https://arxiv.org/abs/1811.01256). the numerical closures and restriction argument are specific to this rule. the theorem gives no size-independent promise about the nonlinear solver, non-power-of-two boards, or an edit window shorter than a period.
