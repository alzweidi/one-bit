# what can one bit claim?

**the basic shortcut was published in 2002.** the potential research contribution is to explain which edits become equivalent in a particular reversible lattice, quantify when that happens and test what it predicts about control of a distant patch. this review found no exact match for that entire question. it cannot establish priority.

## the closest result

[Berrojo et al., DATE 2002, §2.4, p. 5](https://www.cecs.uci.edu/~papers/compendium94-03/papers/2002/date02/pdffiles/08d_4.pdf#page=5) simulate a single upset in a digital circuit. if its state later differs from the reference in exactly one memory element, they classify it together with an upset at that later place and time. they also chain equivalences. this covers delayed returns as well as immediate ones. [Pusz et al., LCTES 2021](https://www.sra.uni-hannover.de/Publications/2021/pusz_21_lctes.pdf) use instruction semantics and data flow to group equivalent errors across operations.

the [reversible argument](argument.md) adds a converse. when two edits yield the same full grid at the same deadline, rewinding both to the later edit must recover the same state. the earlier perturbation must then differ from the baseline in exactly the later flip. this makes it possible to count distinct full grids by the first subsequent **permitted** return to a single difference. short lookahead can miss later returns. even a complete count cannot by itself predict coverage of a small patch, where different grids can look identical.

## what the other work establishes

| prior work | overlap and boundary |
| --- | --- |
| [Shinbrot et al., targeting chaotic orbits](https://doi.org/10.1103/PhysRevA.45.4165) | steering a sensitive system towards a target with small perturbations is established. their setting uses a one-dimensional map. |
| [Bagnoli, Dridi and Fatès, regional controllability](https://arxiv.org/abs/2504.03691) and [Schaeffer, physical universality](https://lukeschaeffer.com/projects/physCA/) | controlling a region is a recognised problem. the former varies boundary values in a one-dimensional automaton. the latter constructs a surrounding configuration to implement a transformation. one bit fixes the rest of the world and varies one remote event. |
| [Bertini et al., §V A](https://arxiv.org/pdf/2407.11960#page=13) and [Vlasov, reversible circuits](https://arxiv.org/abs/2312.13034) | both study how damage spreads. the former analyses randomly drawn permutation circuits. the latter examines defects in two-dimensional second-order automata. the chance that one particular site differs is distinct from the chance that exactly one site in the entire system differs. |
| [Lopez-Piqueres, Gopalakrishnan and Vasseur, Rule 54](https://arxiv.org/abs/2203.05426) | stable travelling excitations and their collisions are established phenomena. a return to a single difference is insufficient evidence for a persistent soliton. |
| [Bagnoli, multi-spin coding](https://arxiv.org/pdf/cond-mat/9810012#page=5) | packing many binary updates into machine words is established. the value of an arm implementation depends on measured performance against equally packed alternatives. |

## propagation and recurrence

the parity rule and some nonlinear variants have two lower outputs that each xor the three other inputs. every one of those inputs is decisive with the others fixed. this resembles [Salo and Törmä’s extremal permutivity](https://villesalo.com/article/CoBaACA.pdf#page=3). their definition concerns a translation-invariant local rule. one bit alternates block origins and can impose different constraints at different corners, so transferring a result requires a separate proof.

[Martin, Odlyzko and Wolfram, §4D](https://www-users.cse.umn.edu/~odlyzko/doc/arch/cellular.automata.pdf#page=26) use polynomial methods on additive automata in multiple dimensions. a [2017 MathOverflow discussion](https://mathoverflow.net/questions/283302/why-do-some-linear-cellular-automata-over-z-2-on-the-torus-have-small-order) specifically analyses reversible linear Margolus rules on square tori with power-of-two sides. the examples include signals travelling at the maximal diagonal speed, short cycles and cancellation. some answers use two layers per iteration. here a tick is one layer.

these are substantial precedents for the linear control. a short period of the entire map, a lower bound on the first return to one changed cell, and the coverage of a chosen region are three separate statements. this search did not locate an earlier bound with the same two prescribed xor outputs and nonlinear freedom in the other two outputs.

## public demonstrations

[Loschmidt](https://github.com/ADB991/loschmidt) allows manual and random edits, replay and inspection of the affected cells. [Neon Margolus Lab](https://github.com/mikhashev/neon-margolus-lab) has reversible two-by-two blocks and a one-bit echo benchmark. [Game of Life Pattern Matching](https://github.com/Digital-Physics/game-of-life-pattern-RL-gym) searches for a chosen future pattern with a sequence of two-by-two writes. [State-Space Doors](https://github.com/DougYouvan/state-space-doors-v1.1.0) enumerates subsets of specified interventions and reports aggregate responses across one-dimensional rules.

the local demo accepts a world seed and a drawing at a fixed deadline. it reports the size of the finite search, independently replays an edit for a hit and includes a separate example of two edits producing the same entire final grid.

## how to challenge the result

compare rules with identical rates of immediate equivalence. measure delayed returns and target coverage separately on held-out worlds. include linear and transport rules where treating target samples as independent is likely to fail. a convincing report should publish those failures alongside any successful prediction.

this was a targeted search of public papers, arXiv and GitHub documentation in December 2026. search terms included dynamic fault collapsing, single-bit equivalence, first return to Hamming distance one, reversible block automata, damage spreading, single-site perturbation, extremal permutivity, finite-torus recurrence, regional controllability and chaos targeting. terminology differs across fields. the repository comparisons refer to documented behaviour, without a line-by-line audit of those codebases.

## exact local reachability

[Margolus (1984)](https://fab.cba.mit.edu/classes/862.16/notes/computation/Margolus-1984.pdf#page=5) describes the alternating block construction. [Rowland and Yassawi](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/automaticity-and-invariant-measures-of-linear-cellular-automata/4756BA06195903E4075BFA34195A406E) develop automatic descriptions of spacetime diagrams for linear cellular automata. their work and the literature on Cartier operators provide substantial precedent for using binary digits to compute coefficients.

the precise candidate contribution in the [linear calculation](linear-census.md) is the stabilisation of the set of 1,147 masks for this rule and patch, invariance to these two exclusion zones from side 64, and saturation of the four parity constraints with at most two edits. the follow-up search included Laurent polynomials, linear cellular automata, automatic sequences, Margolus, single defects and local readout patterns. i found no matching count in the sources reviewed. an equivalent result could appear as a coding theory, control, or lattice model result with different terminology.
