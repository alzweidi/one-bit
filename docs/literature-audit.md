# what was already known?

reviewed 29 december 2026 · [manuscript](../paper/one-bit.pdf) · [proof guide](../formal/README.md)

the most distinctive statement in this project is [theorem 6](../formal/OneBit/GeneralAll.lean). after deleting every nearby source, every **distinct column** of the one-edit control matrix still occurs. one distant site and one age must reproduce every pixel together. the age may change. the result holds for every centred rectangle, at a fixed final phase, on all sufficiently large power-of-two tori.

the papers checked below do not establish that statement. the search does not settle priority.

## where the argument starts

| ingredient | closest source checked | consequence for the claim |
| --- | --- | --- |
| alternating block partitions | [margolus, 1984, §6](https://fab.cba.mit.edu/classes/862.16/notes/computation/Margolus-1984.pdf#page=5) | the geometry is established. |
| four-bit gate | [aaronson, grier and schaeffer, itcs 2017, §3](https://doi.org/10.4230/LIPIcs.ITCS.2017.23), [full text, p. 15](https://arxiv.org/pdf/1504.05155#page=15) | their gate $T_4$ is exactly the linear rule. the classification allows arbitrary circuits. here the wiring is fixed. |
| conservation of loop parity | [kasim and prosen, 2025, §ii, equations 1–2](https://arxiv.org/pdf/2411.19779#page=2) | take tiles as vertices and cells as edges. every gate adds the same bit to all incident edges, so the two increments on a loop cancel. the paper’s particular momentum-conserving gate differs on weight-two inputs. |
| binary cut space | [diestel, graph theory, §1.9](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/diestel1.pdf#page=37) | assigning a bit per tile and taking edge differences gives the usual vertices-minus-components dimension. this explains the relations. it does not show that exterior edits realise all assignments. |
| propagation | [toffoli and margolus, §6.2](https://people.csail.mit.edu/nhm/cam-book.pdf#page=60), [vlasov, equations 29, 31–32 and 39–42](https://arxiv.org/pdf/1407.6553#page=6) | the diagonal-neighbour operator and fibonacci doubling formulae have exact precedents. the present readout uses accumulated tile parities from two initial impulses. |
| edit budget | [cohen, karpovsky, mattson and schatz, pp. 328–329](https://sites.bu.edu/mark/files/2018/02/78-covering-radius.pdf) | write the $M-1$ nonzero effects in $D$ coordinates as columns of $P$. minimum edits for $y$ equal the least weight of $x$ with $Px=y$. the worst budget is the covering radius of the kernel of $P$. the volume argument is standard. |
| proof by checked digit tables | [a. r. cohen, preprint, 2026](https://othermindset.com/library/papers/certified-digit-automata) | a binary digit automaton guessed externally and checked in lean has precedent for population counts. here the certified objects are labelled sets of attainable patterns. |

## what the control papers count

[bagnoli and collaborators, §3.2, equation 6 and §4](https://arxiv.org/pdf/2604.10076#page=7) construct a control matrix indexed by site and time. their 4 × 4 example uses von neumann neighbours and zero boundaries. our sixteen cells are a projection of a larger periodic board. knowing the rank does not recover the number of distinct columns or the two-column sums. even the lists of binary columns `10, 01` and `10, 01, 11` have the same span and different one-edit capabilities.

[boundary control](https://arxiv.org/abs/1606.05122), [regional controllability through graphs](https://arxiv.org/abs/1904.07735) and [regional control by satisfiability](https://arxiv.org/pdf/2504.03691#page=5) treat related ways of influencing a target from outside. [sparse control of linear systems](https://arxiv.org/pdf/1912.12224#page=1) may constrain how many inputs are active **per step**. we count the total number of binary edits in a history.

the separate candidate contribution in [theorem 2](../formal/OneBit/RankClosed.lean) is an exact formula at **every deadline**, including phase, offset and the loss before saturation. conservation explains why a mask may be impossible. the inward propagation of the support constraint, followed by the realisation of the two middle tile-sum fields, explains when all the allowed masks become possible. a bound based on speed alone misses the alignment dependence.

## why the exponent needs a separate argument

[berthé, pp. 404 and 408–409](https://www.numdam.org/article/ITA_2000__34_5_403_0.pdf#page=3) proves matching growth bounds for one-dimensional polynomial rules under coefficient hypotheses. proposition 2.1 counts patterns in automatic double arrays using bounded parent blocks and low digits. [garbe](https://arxiv.org/abs/1304.4635) and [stone](https://arxiv.org/abs/1604.02753) study strings in polynomial powers. [gütschow, nesme and werner](https://arxiv.org/abs/1011.0313), [nesme](https://arxiv.org/pdf/2207.13062#page=5) and [rowland and yassawi](https://arxiv.org/abs/1811.01256) establish substantial background on finite-state spacetime diagrams. [digit extraction from rational functions](https://arxiv.org/abs/1310.8635) also predates this project.

once a fixed set occurs at side $128L$ and all ages reduce to one period, simply counting site–time choices gives a cubic upper bound. the coefficient 1,417 is specific to the reduction. a finite state space alone would also permit a cycle of length greater than one.

[theorem 7](../formal/OneBit/Lower.lean) goes in the other direction. it encodes three independently chosen integers in the last occupied column and its two extreme rows. this gives at least $\lfloor s/8\rfloor^3$ different exterior changes on a square of side $s$. the distance theorem transfers *each one* to the distant set. the exponent is sharp. the leading constant is unknown.

## where the claim stops

- for a 4 × 4 readout, 1,147 and 4,096 are exact numbers for this gate, alignment and phase convention. the second number follows from two-edit coverage and the twelve-dimensional span. it is not a universal property of reversible gates.
- [theorem 8](../formal/OneBit/Odd.lean) gives arbitrarily large counterexamples on sides 96 × 2^k. the [4 × 5 example](sizes.md) separates the source regions at every doubling. the argument leaves other odd factors open.
- a [discussion of linear margolus rules on tori](https://mathoverflow.net/questions/283302/why-do-some-linear-cellular-automata-over-z-2-on-the-torus-have-small-order) gives context for short periods. a [recent classification of affine brickwork dynamics](https://arxiv.org/abs/2612.26764) treats one-dimensional rings and two-bit gates. returning to the same global state and matching a restricted picture are different questions.
- the nonlinear search exhausts a finite interval on a specified board. no general coverage law follows. [earlier notes](prior-art.md) cover damage spreading, equivalent errors and the pilot experiments.

## how to challenge this review

the search covered public paper indexes, arxiv full text, primary papers and selected code and simulator descriptions. starting with the permutation `0ed3b56879a4c21f` was insufficient. searching by the orthogonal gate $T_4$, parity-check edge dynamics and second-order fibonacci propagation found much closer work.

other search terms included regional controllability, intervention matrices, sparse actuators, boundary observability, loop charges, margolus tori, line complexity, accessible blocks, low-complexity substitutions, digital spacetime diagrams, covering radius and automatic arrays. numeric searches included 1,147 with 3,290 and 6,761. numerical agreement on its own cannot establish equivalent definitions.

a serious priority challenge would be a result for a conjugate lattice model that preserves both the observed pixels and the allowed source region. a transformation preserving only global evolution may move a one-cell edit to several cells. some sources were only accessible through abstracts. the search did not cover every language, repository or unindexed thesis.
