# one bit

pick a 4 × 4 picture to draw in the middle of a 64 × 64 board. you get one flip outside the central 32 × 32 square, between 33 and 384 ticks in the past. which bit do you flip, and when?

on seed 141 the drawing below has eleven solutions. the most recent flips **(50, 27)** exactly **66 ticks ago**. by the last tick the two boards differ in 2,088 places. inside the white square, all sixteen pixels match the drawing.

[![seed 141 replayed for 66 ticks. the cross marks the flip and the white square marks the sixteen cells to match.](docs/images/replay.png)](docs/images/solver.png)

[paper](paper/one-bit.pdf) · [lean proofs](formal/README.md) · [arm64 assembly](src/evolve.S) · [data](docs/findings.md)

## try it

on an apple silicon mac with `eor3`, the xcode command line tools and python 3.10 or newer, run this from the project root.

```sh
make demo
```

the first run builds the index for the larger drawings. once the server starts, open [the solver](http://127.0.0.1:61472/#141/9FF6). drag across the target to paint or erase. scrub the trace below the board. **first change** shows when each cell first differed from the original. **difference** shows which cells still differ at the selected tick.

the board is a reversible cellular automaton. the solver runs it backwards, trying all 3,072 sites outside the central 32 × 32 square at each of the 352 ages. the [assembly loop](src/evolve.S) runs 128 histories in parallel. the browser checks the answer independently by rewinding the board, flipping the bit and playing it forwards.

[seed 80015](http://127.0.0.1:61472/#80015/D5F7) opens on the only drawing the solver misses in 1,081,344 attempts. change any pixel and it finds a solution.

| [larger drawings](http://127.0.0.1:61472/scale) | [convergence](http://127.0.0.1:61472/experiment) |
| --- | --- |
| [![the last 4 × 5 drawing on seed 91001](docs/images/scale.png)](docs/images/scale.png) | [![both 8 × 8 boards agree after the second flip at tick three](docs/images/merge.png)](docs/images/merge.png) |
| on seed 91001 the last of 1,048,576 possible 4 × 5 drawings appears at age 5,850. | two different flips, three ticks apart, give the same **entire board** under a different reversible rule. |

for 5 × 5, 6 × 6 and 8 × 8 targets, the browser finds the closest match among the 1,081,344 edits in the shorter search. press control-c in the terminal to stop the local server.

## what one extra gate changes

the board wraps round. each tick splits it into 2 × 2 tiles. the next tick shifts the tiling by one cell along both axes. in the **linear rule** each cell takes the xor of the other three in its tile. the **nonlinear rule** in the solver adds one operation. if the north-east and south-west outputs are both on, toggle the north-west output.

the comparison below the replay tries the same 196,608 edits under both rules, at ages 65 to 128. on seed 141 the linear rule produces **1,147** different drawings. the nonlinear rule produces **62,299**. the longer nonlinear search above reaches all 65,536 on that seed.

there’s a short reason the linear rule gets stuck. look at the middle two pixels of each of the first two rows. each tile overlaps those four pixels in zero or two places. a tick can only change an even number of them. [try changing just one](http://127.0.0.1:61472/#141/6EBD).

four independent checks like this leave 4,096 possible drawings. **at most two distant flips suffice for every one of them**. here’s a pair that switches all sixteen pixels. a filled square means a change. coordinates in the paper count from the centre, while the demo counts from the top left.

```text
 (17, 16)        (−18, 16)          both
 18 ticks         21 ticks

 □ □ □ □          ■ ■ ■ ■          ■ ■ ■ ■
 □ ■ ■ □    xor   ■ □ □ ■    =     ■ ■ ■ ■
 □ ■ □ ■          ■ □ ■ □          ■ ■ ■ ■
 □ ■ □ ■          ■ □ ■ □          ■ ■ ■ ■
```

lean checks [this pair](formal/OneBit/Example.lean) and [the exact counts](formal/OneBit/GeneralFour.lean) on every power-of-two board of side 64 or larger.

## does distance matter?

take any rectangle at the centre. call a flip **exterior** if it lies outside the rectangle and **distant** if it lies outside the central square of half the board’s side. use the linear rule with the last tiling offset by one cell on both axes.

on a sufficiently large power-of-two board, [one distant flip can replace any exterior flip](formal/OneBit/GeneralAll.lean). it must match every pixel in the rectangle at once. it can happen at a different time. the set of possible changes then stays fixed as the board doubles.

### the fifth row on a 768 × 768 board

flip (−130, 129) at age 637. the distant flip at (−254, 255) at age 262 copies the first four rows of the 4 × 5 rectangle. compare the last two pixels.

```text
 nearby       distant
 ■ □ ■ ■      ■ □ ■ ■
 □ ■ □ ■      □ ■ □ ■
 ■ □ ■ □      ■ □ ■ □
 □ ■ □ ■      □ ■ □ ■
 ■ □ □ ■      ■ □ ■ □
```

**every** distant flip that matches the first four rows gets those two pixels wrong, however far back you look. [lean proves this](formal/OneBit/Odd.lean) for side 96 and every subsequent doubling, including 768. [a separate computation](docs/sizes.md) finds 46 missing patterns in total.

### larger drawings

- for a square of side `s`, the number of distinct changes from one flip grows [cubically in `s`](formal/OneBit/Lower.lean) in the stable regime. the proof recovers the location and age of a family of flips from the last lit column.
- with any number of exterior flips, [a formula](docs/rectangles.md) counts the attainable drawings at each deadline. it works for either final tiling on an even board, provided the rectangle leaves at least two spare rows and columns.

## reproduce the results

the proofs use lean 4.37.1, its standard library and python 3.10 or newer. use elan with the [pinned toolchain](formal/lean-toolchain), put the lean distribution on your path or install it under `build/lean/`. the proofs run independently of the mac solver.

```sh
make proofs
python3 scripts/lean_tables.py --check
```

the kernel checks 11,664 transitions. the build compares the [axiom report](formal/axioms.txt), tests that the kernel rejects a one-bit change to a transition or a readout, then replays the proofs.

<details>
<summary>experiments, browser tests and paper build</summary>

| from the project root | what it checks |
| --- | --- |
| `python3 -m unittest discover -s tests -p test_lower.py -v` | the cubic construction with python alone |
| `make test` | native solvers, scalar replays and python tests on apple silicon |
| `make verify` | the tests, linear census and recorded experimental counts |
| `make sizes` | the non-dyadic calculation and direct comparison through side 1,536 |
| `build/audit_sizes --extended` | after `make sizes`, extend the direct comparison through side 3,072 |
| `make audit` | the size comparison, independent coefficient and rectangle calculations and all 1,048,576 first hits in the 4 × 5 search |
| `make stretch` | the [32 × 32 census](results/stretch-32.csv), about 2.3 gib of memory in a recorded run |
| `make paper` | check the diagrams and typeset the [manuscript](paper/one-bit.tex) with tectonic |

for the browser tests and screenshots on the same mac, use node.js 20 or newer.

```sh
npm ci
npx playwright install chromium
npm run test:ui
```

`make study` overwrites the recorded measurements. use a disposable checkout for that command. the [pilot](archive/pilot/README.md) and [study plan](docs/protocol.md) explain how the experiments were chosen.

</details>

## status and licence

the [manuscript](paper/one-bit.pdf) has yet to undergo external peer review. the [literature review](docs/literature-audit.md) covers earlier work and the limits of the search. the [proof guide](formal/README.md) lists the formal results. the [nonlinear counts](docs/scaling.md) apply to the seeds and time windows tested.

the first commits imported an existing local project in dependency order. their dates record the import.

the [licence](LICENSE) permits private, non-commercial study, teaching, evaluation and research. commercial use requires a separate written agreement signed by the author and payment of the agreed fee in advance.
