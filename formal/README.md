# checking the proofs

run `make proofs` from the project root with lean 4.37.1 and python 3.10 or newer. lake uses lean's standard library. no third-party lean packages are required. the numerical solver and the arm64 assembly are independent of the proof build.

## what to read first

| question | declaration | what it proves |
|---|---|---|
| can one distant edit match a nearby one? | [`General.all_rectangles`](OneBit/GeneralAll.lean) | one list of distinct changes for both source regions on every dyadic board above the bound, over all positive ages |
| can the power-of-two condition be dropped? | [`Odd.unbounded`](OneBit/Odd.lean) | the same 4 × 5 pattern separates the two regions above any proposed size threshold |
| how many pixels can be controlled? | [`Rank.finite_rank`](OneBit/Rank.lean) | exact number of reachable pictures at every deadline for arbitrary simultaneous exterior controls on an admissible rectangle |
| what does a second flip buy? | [`GeneralFour.main`](OneBit/GeneralFour.lean) | exactly 1,147 single-edit changes and 4,096 changes with at most two edits, on every side 64 × 2^k |
| is the cubic exponent sharp? | [`Lower.square_growth`](OneBit/Lower.lean) | the last lit column distinguishes at least ⌊s/8⌋³ masks on a square of side s in the stable regime |
| how does the size of the target matter? | [`Asymptotic.history_tail`](OneBit/AsymptoticHistories.lean) | an exponential upper bound on the fraction of attainable square masks reachable with a small edit budget, for either edit policy |
| what if only a few cells are visible? | [`Rank.subset_count`](OneBit/RankGraph.lean) | for a long enough horizon, the exponent is the number of incident tiles minus the number of components |
| can the two example flips be reproduced? | [`Example.figure`](OneBit/Example.lean) | two particular entries in the transposed side-64 field give complementary 16-bit patterns |

all declarations live under `OneBit`. the [full dependency report](axioms.txt) records the assumptions of the named results in [the audit](Audit.lean). the allowed list contains propositional extensionality, classical choice and quotient soundness. a declaration may use a subset. the build checks this list independently of the saved report, compares the report and replays the compiled proof objects with `leanchecker`.

## how the table is verified

[the generator](../scripts/lean_tables.py) proposes values. it has no authority to certify them.

1. [the kernel check](OneBit/Kernel.lean) compares all 1,458 rows with the local expansion and raster formulas in [the reference definitions](OneBit/Engine.lean). each row has eight possible triples of spatial and time digits. [the proof](OneBit/Checked.lean) splits the 11,664 comparisons into small blocks to limit peak memory. each block is reduced by the lean kernel.
2. [the set operations](OneBit/Sets.lean) and [transfer lemmas](OneBit/Transfer.lean) prove that every set bit has a predecessor and that every permitted extension contributes its bit. the tagged subsets are represented exactly, without hashing their contents.
3. [the frontier checks](OneBit/Finite.lean) derive the tagged sets from the root and compare the lists on sides 64, 128 and 256. the fixed point is equality of complete tagged sets. [the restriction checks](OneBit/Restrictions.lean) compare six sites simultaneously for the exceptional nearby sources.
4. [the general argument](OneBit/GeneralAll.lean) combines [far sources](OneBit/GeneralFar.lean), [near sources](OneBit/Near.lean), [the least admissible scale](OneBit/GeneralScale.lean) and [unrestricted positive ages](OneBit/GeneralAge.lean). one matching source and age work for all pixels of the rectangle.
5. [the direct census](Physical.md) separately computes the side-64 list using transposed site words. [the equality proof](OneBit/Reach.lean) identifies it with the forward calculation. [the schedule proof](OneBit/GeneralHistory.lean) connects an arbitrary chronological sequence of flips to the xor of the individual effects.

the 1,458 rows include the starting state and intermediate states. 1,449 windows occur in the stable coarse calculation. 1,417 of these admit distant sources. the final 4 × 4 readout identifies some of their effects, leaving 1,147 distinct masks.

## why the fifth row matters

[`Odd.side768`](OneBit/Odd.lean) uses the same `General.positive` predicate as the dyadic theorem. the side parameter in that predicate is the quarter side, 192 in this example. lean stores the reflected centre (129, −130) of the physical source (−130, 129). [`Odd.counterexample`](OneBit/Odd.lean) covers all sides 96 × 2^k and all initial grids.

1. [the seed](OneBit/OddSeed.lean) verifies the kernel recurrence on side three, including its twelve-step return. this is arithmetic on periodic shifts. the block tiling is used only on even boards.
2. [the cover](OneBit/OddCover.lean) checks 108 distant centres and 48 time residues on side twelve. for each window it finds the word itself in the closed table or all eight of its children. every successful lookup checks the index and the word. induction puts every distant window from side 24 onwards in that table along this sequence of doublings.
3. [the readout](OneBit/OddRead.lean) identifies the high sixteen bits of the five-row change with the four-row readout. [the exclusion](OneBit/OddAvoid.lean) checks the eight ways to get `b5a5` and all the incoming transitions. the fifth row must be `1010`.
4. [the nearby edit](OneBit/OddWitness.lean) ends in `1001`. [the distant edit](OneBit/OddPair.lean) attains `1010` with the same first four rows. these are explicit constructions at every scale. [the census of all 46 missing changes](../docs/sizes.md) is a separate computation outside lean.

## which checks changed?

the three comparisons used by `Reach.main` and the two additional checks now have proof terms that the kernel can verify directly.

| result | comparison |
|---|---|
| `Closure.certificate` | all tagged states at coarse sides 128 and 256, including the distant and exterior windows |
| `Closure.plateau` | the readout lists at 64 and 128, and the distant list at 256 |
| `Reach.agree` | the full forward list and the transposed catalogue on side 64 |
| `Closure.early` | the distant and exterior counts on sides 8, 16 and 32 |
| `Closure.shifts_cert` | the six-site restrictions and the two fixed points used to replace nearby sources |

the two `#guard` statements in [the direct census](OneBit/Physical.lean) still run as regression tests. no theorem relies on the outcome of a guard.

## two boundary cases

on a 10 × 10 torus take the 4 × 8 rectangle starting at the origin. at a deadline of five layers the number of possible changes is 2²⁰ with final phase zero and 2²² with final phase one. with six layers both reach 2²². [the exact counts](OneBit/RankClosed.lean) use the exterior edit map itself.

for a square of side `s`, write `r = floor(log₂ s)` and choose integers `0 ≤ p < q`. with at most `floor(p s² / (2 q r))` edits, the attainable fraction is at most `2^(−floor(s² / (8 q)))` once `s ≥ max(8 q, 2^(4 q d))`, where `d = 1 + floor(log₂(32 q × 1417))`. this applies in the stable regime for both source regions. the proof counts outcomes of chronological schedules. the paper derives the real-valued limit from this integer bound by choosing a rational between the budget factor and one.

## reproducibility

`make proofs` checks the saved data. the fault tests run in temporary files and leave the table untouched. to check that the proposed inputs and diagrams regenerate byte for byte, use

~~~sh
python3 scripts/lean_tables.py --check
python3 scripts/figures.py --check
~~~

the [wave notes](Wave.md) give the shift identities and the [rectangle notes](Rectangles.md) describe the duality argument. the paper's numbers for larger targets use experimental mask counts. [the budget proof](OneBit/Budget.lean) checks the arithmetic of the numerical bounds given those counts. the nonlinear assembly, survey of earlier work and any claim of research priority fall outside the formal results.
