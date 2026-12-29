# follow-up protocol

this is a local analysis plan recorded before the permutation scan, not an externally registered study. it follows an exploratory pilot and a hand calculation. the full rule and its proposed three-tick return rate were already known.

## primary comparison

vary spatial wiring while holding all immediate damage counts fixed. use each of 24 independent permutations of the four input positions and 24 permutations of the outputs of the pilot full rule. publish all 576 assignments, and count distinct truth tables separately. do not treat renamings as independent samples.

draw a uniformly random binary torus and flip one uniformly selected position. tilt the alternating partition so the initial update contains that position. a return means the entire system differs from its unperturbed counterpart in just one place. test whether the exact probability of splitting at tick one and returning at tick three is constant across these assignments. with no restricted edit mask this is the earliest possible delayed return on an even square with side at least six. count all configurations analytically or exhaustively, no threshold for significance.

## cross-checks and exploration

check the original rule and two extremes against fresh direct simulation on an even torus, using identical starting states across rules. report denominator and uncertainty. use a linear rule and the pilot short rule as controls. look for a counterexample to using a one-tick statistic to predict later behaviour. study local target coverage separately. full states can differ even when all observed target cells agree.

all claims on longer delays, finite-size behaviour and target coverage are exploratory. keep pilot seed numbers 1–160 out of new measurements. a negative result is useful. a priority claim requires a stronger literature review and independent replication.

## exploratory paired comparison

after deriving the lower-front bound, compare the linear rule and short rule on a 64×64 torus. use 16 new seeds 70001–70016, with the pilot generator. take one block of 64 ages (65–128) and all 3,072 permitted sites. the maximum gap between ages is 63. both rules should yield exactly 196,608 distinct full grids per seed. compare the same central 4×4 target across the rules. as an edge check add age 129 on seed 70001. compare full grids exactly, including every bit. repeated effects on a fixed target are expected even if all full grids differ. this analysis was chosen after seeing the pilot results for longer windows.

## live solver follow-up

use 256 new seeds 80001–80256, in order, with the short rule and the exact live window (ages 33–384 inclusive). a hit may use any of 3,072 sites. record the number of missing patterns at 64, 128, 192, 256 and 352 ages, and the first age at which all patterns have appeared if it exists. retain failures as right-censored observations. compare the **mean missing count** at each checkpoint with the expectation under independent uniform draws, 65536 × (1 − 1/65536)^(3072 × ages). the draws in this deterministic system need not be independent. this is a descriptive guide with no significance test. record native search time per process separately from deterministic results. this follow-up was selected after pilots on other seeds.

## post-hoc analysis

after inspecting the 256-world results, extend the search for the two misses through age 512 using the pilot in compiler vector mode and replay the first successes separately. both are checks on the observed failures. the exact linear count across grid sizes, the sumset, and the parity argument also arose from investigating the data. these are mathematical claims with reproducible finite checks. they were not predictions in the initial plan.

## larger targets and independent calculations

the larger-target study is exploratory. it uses 16 new seeds 91001–91016 on a common 352-age window and one extension on seed 91001 through age 6,176. no estimate of the fraction of worlds with complete 4×5 coverage is inferred from that extension. both earlier 4×4 results were known before developing the separate finite-torus proof. it shares no implementation with the polynomial checker. see [scaling](scaling.md) for the comparison and reproduction details.
