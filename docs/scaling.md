# how much can one flip draw?

**one nonlinear flip reached every possible 4×5 drawing in one world. a separate linear system has a provable ceiling even when we give it arbitrarily many remote flips.** the experiments below separate the effects of the rule, the target size and the number of possible edits.

![the last 20-bit drawing, replayed from its first successful edit](images/scale.png)

## larger targets with the nonlinear gate

the board has 64×64 cells. the source must be outside the middle 32×32 square. a target of width w and height h begins at (32 − floor(w/2), 32 − floor(h/2)), with x increasing to the right and y downwards. the picture is read at a single fixed deadline. the last layer has odd origins. all other cells are free. each larger drawing contains the smaller ones as subrectangles.

we ran 16 new worlds with seeds 91001–91016. every row in the first results column uses the **same 1,081,344 candidates per world**, from 33 through 384 ticks before the deadline. the second experiment extends only the first world through age 6,176 for a total of 18,874,368 candidates.

| drawing | mean distinct pictures, short run | share of possible pictures | distinct pictures, extended run on seed 91001 |
|---|---:|---:|---:|
| 4×4 | 65,536 | 100% | 65,536 |
| 4×5 | 674,155.56 | 64.29% | 1,048,576 |
| 5×5 | 1,062,975.50 | 3.17% | 14,433,344 |
| 6×6 | 1,080,355.81 | 0.001572% | 18,870,778 |
| 8×8 | 1,081,054.38 | 5.86 × 10⁻¹²% | 18,874,023 |

the [recorded counts](../results/large-targets.csv) come from the [native implementation](../src/large_targets.cpp). a 4×5 picture has 20 bits. with the short window, the number of attempts is only slightly larger than the number of possible pictures. repeated hits matter. with the extended window on seed 91001, exactly one picture was still absent through age 5,849. the next age supplied it. [open this example locally](http://127.0.0.1:61472/scale).

| last 4×5 picture | cell to flip | ticks before deadline |
|---|---|---:|
| F9FD1 | (9, 0) | 5,850 |

a compiler-vector c implementation with a different output order independently checked **every first edit** for all 1,048,576 pictures. the two index files matched byte for byte after ordering their pixels alike. the browser also recomputes each selected result using scalar JavaScript. the full 4×5 index is cached locally. the 5×5 through 8×8 controls search the shorter list in the browser, minimising the number of mismatched pixels. ties favour the most recent edit, then row order. the totals displayed in the demo refer to the fixed seed 91001.

the extended 5×5 search reached 43.01% of its 33,554,432 pictures. counting alone rules out full coverage in that window. with 3,072 choices per age, even an ideal search without repeated hits would require at least 10,923 ages for a 5×5 drawing. this is a necessary condition. it gives no guarantee of a hit. all these measurements are finite, and full coverage on one seed does not establish coverage for other worlds.

there were 4,634 repeated 8×8 outputs beyond the first occurrence across the 16 short runs. every repetition occurred within the first 32 ages. these are local collisions. the [delay bound](argument.md) prevents collisions of the full boards for those pairs of edits. the observation is a useful check against treating candidate drawings as independent uniform samples.

## linear rule, one flip

in the linear system, a mask records which target pixels change. xor with the original picture translates masks to pictures. their count is independent of that picture. the table gives the eventual counts on power-of-two square boards, with a full period of possible ages and a flip outside the central half-width square. the onset column is the smallest board side after which that **set of masks** stays fixed under every doubling for this placement.

| target | one flip | onset | all allowed pictures | flips needed in the worst case |
|---|---:|---:|---:|---:|
| 4×4 | 1,147 | 64 | 4,096 | 2 |
| 4×5 | 1,994 | 128 | 16,384 | 2 |
| 5×5 | 3,290 | 128 | 131,072 | 2 |
| 5×6 | 4,836 | 128 | 1,048,576 | 3 |
| 6×6 | 6,761 | 128 | 16,777,216 | 3 |
| 8×8 | 17,237 | 128 | 2⁴⁰ | ≥4 |
| 16×16 | 160,929 | 256 | 2¹⁴⁴ | ≥10 |
| 32×32 | 1,374,257 | 512 | 2⁵⁴⁴ | ≥33 |

[full size table](../results/atlas.csv) · [32×32 run](../results/stretch-32.csv) · [exact edit counts](../results/edit-budgets.csv)

the original 64×64 board is smaller than the eventual threshold in several rows. on that board the 6×6 target has **6,305** one-flip effects and the 8×8 target has **13,589**. the first five worst-case budgets in the table also hold for the 64×64 board. a bound marked ≥ is a lower bound obtained by counting possible subsets of nonzero masks. the true minimum could be higher.

## where the two-flip result breaks

for the stable 5×6 target, two edits reach 1,040,063 of the 1,048,576 allowed changes. exactly **8,513 need a third**. at 6×6 the two-flip set contains 8,182,741 of 16,777,216. all remaining 8,594,475 need a third. there are other drawings outside the allowed space which no number of linear flips can reach.

let U contain every single-edit mask and zero. each new edit replaces the current set S by all xors of one element of S and one element of U. including zero permits fewer edits. a repeated edit cancels, so reusing an event cannot create a false positive. the [driver](../scripts/budget_scan.py) checks that each mask satisfies the parity equations and that their span has the dimension predicted by the [rectangle theorem](rectangles.md). these calculations allow multiple flips in one layer.

two implementations check every count through rank 24.

1. the [integer Walsh–Hadamard transform](../src/budgets.cpp) computes xor convolution after projection onto independent pivot coordinates. positive counts indicate exactly the next reachable set. all entries are converted to zero or one before the next convolution. at length n the sum of absolute spectral products is at most n² by Cauchy–Schwarz and Parseval. thus intermediate sums fit in signed 64-bit integers through n = 2²⁴.
2. the [direct calculation](../src/check_budgets.cpp) retains the free pixels after removing the leading pixel of each independent parity constraint. it marks every pairwise xor and checks every remaining mask for a representation by a pair plus one more edit. it uses no transform.

## three separate proof questions

* [the independent doubling proof](independent-check.md) recovers the 1,147 masks from finite-torus impulse dynamics. it also derives a uniform bound for fixed-size targets. the [original calculation](linear-census.md) uses a rational series instead.
* [the spatial restriction proof](complexity.md) establishes that, beyond an explicit board size, even moving the edit anywhere outside the drawing adds no new one-flip effects. for a centred square of side s, the number of single-flip effects grows at most as a constant times s³.
* [the rectangle theorem](rectangles.md) counts all reachable linear pictures at finite deadlines when arbitrary outside edits are allowed. it covers even board sizes that are not powers of two. its eventual rank grows quadratically in the target side, so the number of possible pictures in that span grows exponentially in area.

these are project-internal proofs and replications. the [literature audit](literature-audit.md) distinguishes candidate contributions from known ideas. no priority or peer review is claimed.
