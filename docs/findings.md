# one bit measurements

all runs here used the code in this repository on an apple m5 pro with 18 cpu cores, 24 gb of memory and apple clang 21.0.0. the c and c++ programs use native optimisation. the python analysis uses the standard library. run `make verify` from the project root to reproduce the counts below. the [other checks](../README.md#reproduce-the-results) cover the proofs, the independent audits and the largest census. the [study plan](protocol.md) separates planned comparisons from exploratory follow-ups.

## a one-pixel challenge

seed 141 has unedited centre `2EBD`. change the second pixel of the first row to request [`6EBD`](http://127.0.0.1:61472/#141/6EBD). the difference is `4000`. just one pixel in the top middle 2×2 square changes. each linear layer changes an even number there, and each permitted edit is outside the drawing. this is a short certificate of impossibility for the linear rule. the nonlinear solver finds 11 solutions in the live window. the most recent flips cell (13, 9) exactly 72 ticks before the end. a separate python replay confirmed that witness.

picture bits are in row order, most significant bit first. a seed is a 32-bit unsigned integer. for each final board cell in row order, update the seed to `1664525 * seed + 1013904223` modulo 2³² and read its high bit. a tick is one block layer. reverse odd origins first, then even. to test an edit of age a, rewind a ticks, toggle the selected cell and play the a layers in reverse order using the forward rule.

## holding the number of full futures fixed

for each seed from 70001 to 70016, each rule had exactly 3,072 × 64 edits at ages 65–128. the [comparison](../src/control.cpp) sorts the entire 4,096-bit boards and checks equality, including cells outside the picture. all 196,608 boards were distinct for both rules in every run. the largest age separation is 63. the [delay bound](argument.md) rules out equal final states starting from any baseline under either rule in this window.

the linear rule produced exactly 1,147 distinct 4×4 pictures. the nonlinear rule, called `short` in the data, averaged 62,255.5625, or 94.9944% of the possible drawings. dividing by 1,147 gives 54.28 times the coverage. this ratio measures the number of drawings. all 32 runs and two boundary controls are in [control.csv](../results/control.csv).

adding age 129 on seed 70001 creates a gap of exactly 64. of 199,680 candidates the linear rule still has 196,608 distinct boards, as predicted by its period. the nonlinear rule has 199,680. with infinitely many ages and only finitely many boards, a repeat is inevitable. this run does not locate the first nonlinear repeat.

## how far one nonlinear flip goes

the larger live window searches ages 33–384. we ran [256 more seeds](../results/coverage.csv), 80001 through 80256, for 276,824,064 candidate edits. the five checkpoints count ages starting at 33. the reference column uses independent uniform draws from 65,536 pictures. the edits actually share a deterministic history, so that reference is only a comparison.

| ages searched | last age | mean missing drawings | independent reference |
|---:|---:|---:|---:|
| 64 | 96 | 3,328.2461 | 3,262.7706 |
| 128 | 160 | 165.7695 | 162.4401 |
| 192 | 224 | 7.9609 | 8.0872 |
| 256 | 288 | 0.3867 | 0.4026 |
| 352 | 384 | 0.0078 | 0.0045 |

of 256 seeds, 254 produced all drawings. the two empty final-age entries are misses in this window. an extended compiler-vector search through age 512 found the following first hits in age order starting at age 33. coordinates start at zero. the [test](../tests/test_control.py) also replays both witnesses in scalar python.

| seed | only missing picture | first hit after extension | cell (x, y) |
|---:|---|---:|---|
| 80015 | [D5F7](http://127.0.0.1:61472/#80015/D5F7) | 412 ticks earlier | (9, 5) |
| 80148 | [CFAD](http://127.0.0.1:61472/#80148/CFAD) | 405 ticks earlier | (18, 0) |

the [recorded run](../results/timing.csv) had median native search time **75.9 ms** and range **69.7–103.2 ms**. the timer in [solve.c](../src/solve.c) surrounds the parallel search, including rewind, simulation and readout. it excludes process startup, indexing, transfer and rendering. the browser reports a separate lookup time. reruns vary with load and temperature. no claim of a speed advantage over compiler output follows from this measurement.

## can two flips have exactly the same future?

compare two alternative histories with one flip each. their entire worlds can agree if the first flip later differs from the baseline at exactly the second flip's site. when the first flip splits into several changed cells on the first tick, the earliest possible return to one cell is tick three. the [worked example](argument.md) uses the pilot's four-gate rule, called `full`. it is different from the live solver's rule.

![two different edits lead to identical worlds](images/merge.png)

for each of 576 input and output rewirings of that rule, the number of first-tick differences is distributed identically. among the 64 possible pairs of a local word and a flip, 20 change one output, 22 change two, 20 change three and 2 change four.

the exact chance of splitting at tick one and returning to a single difference at tick three has **28 distinct values**. it is zero for 120 wirings and reaches 509/131,072 for eight. the original gives 3/4,096. these are joint probabilities for a uniform baseline and corner on an even torus of side at least six. the [full enumeration](../results/wiring.csv) lists each truth table. spatial renamings are related and the rows should not be treated as independent measurements.

the [c++ enumerator](../src/returns.cpp) and [conditional python calculation](../scripts/factor.py) agree on all 576 exact fractions. we also ran two million paired-board trials per rule and size for five rules on sides six and eight. these [20 million rule evaluations](../results/simulation.csv) reuse random draws across rules at each size. for the original rule, the two counts were 1,491 and 1,440, against an expectation of 1,464.84 with standard deviation 38.26 per size.

## what remains open

the [linear count](linear-census.md) and [delay bound](argument.md) are mathematical arguments with finite computer checks. the [family scan](../results/family.txt) enumerates all 331,776 rules with two prescribed outputs for the first-tick classification. its sampled trajectories test the implementation. the proof is what extends the bound to every starting state.

the nonlinear coverage results concern a fixed generator, one target alignment and a finite set of seeds. a useful next experiment would fix the rule and flip budget in advance, then compare independently generated boards, structured low-entropy boards and shifted targets. a counterexample to full coverage would be especially informative. independent review of the polynomial calculation and a broader prior-art search should precede any priority claim.
