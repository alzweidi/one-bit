# one bit

how many pictures can you draw by changing one bit in the past?

take a 64 × 64 board. draw a square around the middle sixteen pixels. you can flip any cell outside the central 32 × 32 region, at any point in a 64-tick cycle. that gives you **196,608 ways to intervene**.

only **1,147** different changes appear inside your drawing. a second flip brings the total to **4,096**. even a million flips cannot give you a 4,097th.

[read the paper](paper/one-bit.pdf) · [check the proofs](formal/README.md) · [inspect the assembly](src/evolve.S) · [see the measurements](docs/scaling.md)

## two flips that switch every pixel

each tick divides the board into 2 × 2 tiles. every cell takes the xor of the other three cells in its tile. the next tick shifts the tiling one place on both axes. the edges wrap round.

these are the changes caused by two distant flips. a filled square means that the pixel switched. coordinates are relative to the centre.

```text
 (17, 16)        (−18, 16)          both
 18 ticks         21 ticks

 □ □ □ □          ■ ■ ■ ■          ■ ■ ■ ■
 □ ■ ■ □    xor   ■ □ □ ■    =     ■ ■ ■ ■
 □ ■ □ ■          ■ □ ■ □          ■ ■ ■ ■
 □ ■ □ ■          ■ □ ■ □          ■ ■ ■ ■
```

no single exterior flip switches all sixteen pixels. these two do. [lean checks the example](formal/OneBit/Example.lean) and [proves the exact counts](formal/OneBit/GeneralFour.lean) on every power-of-two board of side 64 or larger.

## what distance costs

pick a rectangle in the centre of the board. flip a cell just outside it and look at the change inside. on a sufficiently large power-of-two board you can always get **the same change from beyond the central half-width square**. you may have to pick a different time. the same distant flip has to match every pixel at once.

three questions lead to three different proofs.

| question | result |
| --- | --- |
| can a distant flip always stand in for a nearby one? | [yes, above an explicit size bound](formal/OneBit/GeneralAll.lean). the whole set of changes then stays fixed as the board doubles. |
| how fast does that set grow with a square drawing? | [cubically in the side length](formal/OneBit/Lower.lean). for a family of flips, the top and bottom of the last lit column tell you where and when each flip happened. |
| what if you can flip as many exterior cells as you like? | [an exact formula](docs/rectangles.md) gives the number of changes at every deadline, even when the board size is not a power of two. |

### where it breaks

watch a 4 × 5 rectangle on a 768 × 768 board. flip (−130, 129) at age 637. a distant flip at (−254, 255) at age 262 copies the first four rows. look at the last two pixels.

```text
 nearby       distant
 ■ □ ■ ■      ■ □ ■ ■
 □ ■ □ ■      □ ■ □ ■
 ■ □ ■ □      ■ □ ■ □
 □ ■ □ ■      □ ■ □ ■
 ■ □ □ ■      ■ □ ■ □
```

**every** distant flip that gets the first four rows right gets those two pixels wrong. [lean proves this](formal/OneBit/Odd.lean) for every positive age on sides 96, 192, 384, 768 and every subsequent doubling. raising the size bound alone cannot repair the theorem. [see the proof and the other 45 missing patterns](docs/sizes.md).

## try the experiment

the demo adds a single nonlinear operation to the tile rule. it searches for a flip that produces your drawing, then plays both histories forwards to check the answer. the linear comparison uses the original rule.

on apple silicon with xcode command line tools, python 3.10 or newer and a chip supporting `eor3`, run from the repository root

```sh
make demo
```

open [the solver](http://127.0.0.1:61472/). the first build prepares the larger drawing index. stop the server with control-c.

drag across the target to paint or erase a stroke. **first change** shows when the two histories first diverge at each cell. switch to **difference** to see just the cells that disagree at the selected tick. hover over a cell to inspect it, or drag the trace below the board to scrub through the replay. the height of each bar gives the number of cells that differ at that tick.

[![the final missing 4 × 5 drawing and the distant flip that produced it](docs/images/scale.png)](http://127.0.0.1:61472/scale)

- [find the last picture](http://127.0.0.1:61472/scale). for seed 91001 the search found all 1,048,576 possible 4 × 5 drawings. the last one appeared at age 5,850. that is a result for one starting board.
- [try a near miss](http://127.0.0.1:61472/#80015/D5F7). one drawing is missing from this seed’s 352-tick search. change a pixel and replay it.
- [watch two histories merge](http://127.0.0.1:61472/experiment). a different reversible rule lets two distinct edits lead to the same entire board.

the [main solver](docs/images/solver.png) tries 3,072 sites at ages 33 to 384. [the assembly](src/evolve.S) runs 128 candidate histories per vector. the information comes from the site and time you choose as well as the bit you change.

## reproduce the results

the proofs use lean 4.37.1, its standard library and python 3.10 or newer. use elan with the [pinned toolchain](formal/lean-toolchain), put the lean distribution on your path or install it under `build/lean/`. the proof build is independent of the apple silicon solver.

```sh
make proofs
python3 scripts/lean_tables.py --check
```

the kernel checks 11,664 transitions. the build compares the [axiom report](formal/axioms.txt), rejects a one-bit change to either a transition or a readout and replays the proof objects. the numerical experiments have separate checks.

| from the project root | what it checks |
| --- | --- |
| `python3 -m unittest discover -s tests -p test_lower.py -v` | the cubic construction with plain python on any platform |
| `make test` | native solvers, scalar replays and python tests |
| `make verify` | the tests and deterministic experimental results |
| `make sizes` | check the non-dyadic fixed point and compare both source regions up to side 1,536 |
| `build/audit_sizes --extended` | after `make sizes`, repeat the direct catalogue comparison through side 3,072 |
| `make audit` | the size comparison, independent coefficient and rectangle calculations, plus every first hit in the 4 × 5 search |
| `make stretch` | the [32 × 32 census](results/stretch-32.csv), about 2.3 gib of memory in a recorded run |
| `make paper` | the figure data and [latex manuscript](paper/one-bit.tex), using tectonic |

for browser tests on the same mac, use node.js 20 or newer.

```sh
npm ci
npx playwright install chromium
npm run test:ui
```

`make study` replaces the recorded measurements. use a disposable checkout for that command. the [pilot](archive/pilot/README.md) and [follow-up protocol](docs/protocol.md) explain how the experiments were chosen.

## research status and licence

the manuscript is private and has not undergone external peer review. the [literature review](docs/literature-audit.md) identifies earlier results and the limits of the search. the [larger counts](results/atlas.csv) and [nonlinear runs](results/large-targets.csv) are measurements. the [proof guide](formal/README.md) lists exactly what lean establishes.

the initial commits import an existing local project in dependency order. their dates record the import.

the [licence](LICENSE) allows private, non-commercial study, teaching, evaluation and research. commercial use requires a separate written agreement with the author and payment of the agreed fee in advance.
