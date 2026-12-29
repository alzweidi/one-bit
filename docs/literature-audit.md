# literature audit of the reachability result

**verdict, 29 December 2026.** the control problem, polynomial methods, finite-state digit extraction and short periods of linear block rules all have strong precedents. the closest control paper even uses a 4×4 grid. the sources checked below gave no matching statement of the [1,147-mask result](linear-census.md), the 4,096-mask saturation with two flips or the [uniform equality of the two exclusion zones](complexity.md). these are plausible research contributions. this search cannot establish priority.

## checking the rule itself

in little-endian corner order NW, NE, SW, SE the local permutation is `0ed3b56879a4c21f`. it complements all four bits precisely when the input has odd parity. this description is invariant under relabelling all corners by the same permutation. the empty and full blocks are fixed.

* [Margolus (1984), §6](https://fab.cba.mit.edu/classes/862.16/notes/computation/Margolus-1984.pdf#page=5) describes the same alternating partitions. that establishes the geometry.
* [Mishin's simulator documentation](https://dmishin.github.io/js-revca/help.html) provides explicit decimal tables. Critters maps 0 to 15 and 7 to 1. here those outputs are 0 and 8. Tron interchanges empty and full blocks. the billiard ball model, diagonal swap and single rotations preserve particle count. here the input 1 produces 14, tripling its population. the [JETCARP rule descriptions](https://jprodgers.github.io/jetcarp/automata/margolus.html) corroborate these distinctions.
* a search for the exact hexadecimal string also matched an unrelated [programming puzzle](https://codegolf.stackexchange.com/questions/94384/become-the-champion/94421). a four-bit table on its own does not specify a spatial partition or dynamics. this audit makes no claim of inventing the local map.

## strongest overlaps

| source | what it establishes and how it bears on one bit |
|---|---|
| [Bagnoli et al., General control of linear cellular automata, §§3.2–4](https://arxiv.org/pdf/2604.10076#page=7) | this April 2026 preprint constructs a binary matrix of effects indexed by control site and time and uses rank for independent controllability. its 4×4 example has von neumann neighbours and zero boundaries. one bit projects the effects of distant impulses on a larger periodic board onto a patch and asks how many **distinct columns** and **pairwise xors** occur. rank alone cannot give either count. |
| [Bagnoli, El Yacoubi and Rechtman, boundary control](https://arxiv.org/abs/1606.05122) and [Dridi et al., graph approach](https://arxiv.org/abs/1904.07735) | reaching a chosen region with controls outside it is an established problem. boundary control sequences offer more freedom than choosing a single spacetime location on a fixed history. |
| [MathOverflow discussion of linear Margolus rules](https://mathoverflow.net/questions/283302/why-do-some-linear-cellular-automata-over-z-2-on-the-torus-have-small-order) | the same family of dyadic square tori appears here with matrix representations over block translations, periodic folding and a general finite-group period bound. for this rule the two-layer map fixes constant block configurations. applying the stated general bound on the $M$ by $M$ block torus gives recurrence after $2M$ two-layer updates. the [specific calculation here](argument.md) gives $M$ updates, or $N=2M$ ticks. neither statement counts projected effects. |
| [Sirt, Fischer and Arikan, Exact finite affine dynamics of reversible binary brickwork cellular automata](https://arxiv.org/abs/2612.26764) | this December 2026 preprint classifies periodic one-dimensional rings using gates acting on two bits. the geometry, gate size and measured property differ from a two-dimensional four-bit gate with a spatial readout. |
| [Gütschow, Nesme and Werner](https://arxiv.org/abs/1011.0313), [Nesme, including the correction in §1](https://arxiv.org/pdf/2207.13062#page=5), [Rowland and Yassawi](https://arxiv.org/abs/1811.01256) | these papers give substantial precedent for finite-state descriptions of spacetime diagrams. their methods make polynomial growth of reachable patch counts a natural question. the finite torus, two exclusion predicates and precise functional closures here require additional work. |
| [Rowland and Yassawi on rational functions](https://arxiv.org/abs/1310.8635) | computing coefficients modulo primes via digit operators and finite automata is established. the 48-dimensional numerator space and its specific high-digit functional calculation are what should be checked in this application. |
| [Garbe, coefficient patterns](https://arxiv.org/abs/1304.4635) and [Stone, line complexity](https://arxiv.org/abs/1604.02753) | counting distinct local patterns over space and time is a well-developed subject under the name **line complexity**. their one-dimensional strings arise from polynomial powers. one bit counts rectangular masks on two-dimensional tori with specified source locations. |

for the [rectangle theorem](rectangles.md), the follow-up also checked exterior control, parity conservation, alternating tiles, observability and finite horizons. [Some Control and Observation Issues in Cellular Automata](https://content.wolfram.com/sites/13/2021/09/30-3-7.pdf#page=10) discusses control matrices and regional controllability. the methods have clear precedents. i found no matching expression for the two inset tile counts that determine the rank at each deadline for this gate.

the [earlier review](prior-art.md) covers prior art on fault equivalence, regional control, damage spreading and existing public demos. the strongest candidate claim after both searches is the exact relation between the two source restrictions for this particular block rule. the 4×4 count and the jump from one flip to two give concrete examples. for a fixed patch, general finite-state reasoning may give eventual periodicity as the exponent in $N=2^n$ grows. establishing a fixed point with period **one** and identical restricted sets requires more.

## search record and limits

the follow-up used web search, full-text arXiv search, primary abstracts and selected paper sections. the searches included

* `0ed3b56879a4c21f`, `0,14,13,3,11,5,6,8`, `Margolus XOR of the other three`, `odd parity complement`, `Critters`, `Tron`, `linear reversible brickwork` and `block automata finite torus`.
* `regional controllability`, `single site`, `Boolean control matrix`, `minimal flips`, `sparse control`, `Lights Out`, `two-dimensional von Neumann` and `linear cellular automata controllability`.
* `accessible blocks`, `line complexity`, `additive cellular automata single seed`, `spacetime diagrams`, `automaticity`, `Laurent polynomials`, `Cartier operators`, `power of two` and `finite torus`.
* the numeric signatures `129, 441, 1011, 1147` and `1147, 3290, 6761`, with searches scoped to indexed GitHub, conwaylife and OEIS pages where relevant.

some sources were available only by abstract or excerpt. this was an English-language search of indexed public material, with no exhaustive repository crawl, paid citation index or author contact. a result may appear under a different coordinate system, dual model or terminology. before a priority claim, seek outside review from both cellular-automata control and automatic-sequence researchers.
