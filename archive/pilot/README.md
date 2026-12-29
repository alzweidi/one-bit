# one bit feasibility study

these are exploratory cpu experiments, run on a 24 gb, 18-core apple m5 pro with apple clang 21.0.0. they measure a finite reversible binary cellular automaton. this folder contains the raw measurements and small command-line experiments. there is no interface or production package. run in a fresh copy because timing scripts append new rows and overwrite local scratch files. original measurements remain under measurements/.

## start here

on apple silicon macos with xcode command line tools, from this folder, run the following to enumerate the short rule on seed 141 and check one witness for each 4×4 target in a separate scalar loop. the checks use assertions. keep assertions enabled.

    clang -O3 -fblocks -mcpu=native -DLEN=352 -DAGE=33 verify_all.c -o verify_all
    ./verify_all 141

the expected last line is "all 65536 scalar replays matched". for the twenty tested seeds, run this from zsh or bash.

    for seed in {141..160}; do ./verify_all "$seed" || break; done

for the matched three-way timing comparison and byte-for-byte comparison of all 25-cell output records, run the following.

    bash interactive.sh
    python3 analyse.py *.timing

the short rule retains one nonlinear update after the linear mixing. short.c uses paired xors, triple.c uses three-input xor instructions, and shortc uses compiler-generated code from 128-bit vector C. the same initial state is used by the three methods for each seed. timings include reconstruction, enumeration, extraction of the final 25 pixels for every candidate and resolving equivalent edits. they exclude table construction, aggregating distinct targets, file I/O, scalar validation and drawing. the 4×4 extraction reads the first three columns of the 3×5 region for four rows and then the four cells immediately to their left. bit ordering is immaterial for counts. verify_all.c checks the positions directly. it shares the rule definition with the packed implementation.

## what varies

all trials start with a seeded present, reconstruct earlier states using inverse 2×2 block updates and consider toggling one cell once. the square wraps around both axes. its central half-width square is excluded as an edit site. there are 3,072 permitted positions in the 64×64 experiments. choosing both time and position supplies many bits of choice. no other final cells are constrained. a hit is valid for exactly the specified tick. the expression "reached all" only applies to the stated seeds, rule, time range and target region. it does not generalise to every starting state.

the original rule has four nonlinear updates. check the original 3×5 experiment with the first command pair. the matched comparison below compares all candidate outcomes for seeds 101 through 120 using vector C and assembly, with and without one-step pruning. the script compares each 25-bit output using cmp. the per-run sum in the logs is only a diagnostic.

    clang -O3 -fblocks probe.c -o probe
    ./probe 1 check
    bash builds.sh
    clang -O3 -mcpu=native -fblocks pruned.c -o pruned
    clang -O3 -mcpu=native -fblocks -DVECTOR pruned.c -o vpruned
    bash compare.sh
    python3 analyse.py *.fresh

when an earlier flip becomes a single changed cell at the next tick and that later flip is permitted, the two futures agree exactly from then on. the pruned version redirects the earlier result to the later candidate, even through multiple such links. this detects only a subset of all equivalent histories.

## other runs

after builds.sh above, run ./arm128 1 or ./arm256 1 for the larger grids. the following is the long sweep of 24,772,608 possible edits at ages 65 to 8,128, with the original rule in vector C. the long sweep and scaling runs check 12 sampled scalar replays each. they do not independently replay every reported hit.

    clang -O3 -mcpu=native -fblocks -DVECTOR -DLEN=8064 pruned.c -o longrun
    ./longrun 1

the variants keep the first zero to three nonlinear updates in vector C. vpruned is the original four-update variant. the trials use seeds 121 to 140.

    python3 variants.py
    for i in 0 1 2 3; do clang -O3 -mcpu=native -fblocks -DVECTOR rule$i.c -o rule$i; done
    for seed in {121..140}; do for name in rule0 rule1 rule2 rule3 vpruned; do ./$name "$seed" >> "$name.rules"; done; done
    python3 analyse.py *.rules

## reading the logs

trial.log and verified.log are the original 3×5 run over 100 seeds. checked4.log is the all-shapes 4×4 verification. interactive.log is an initial vector C run. files ending in .timing are the final paired short-rule trials. the .fresh files use the original rule. arm64.log and vec64.log are separate initial trials. larger-grid files use five seeds for 128² and one for 256². no thermal isolation or dedicated cores were used.

except for the original probe and validation messages, the columns are grid side, minimum age, number of ages, candidate count, seed, elapsed milliseconds, diagnostic sum, 3×5, 4×4, 4×5, 5×5, and optionally number redirected. each target field shows distinct outcomes for the first age, then distinct outcomes over all ages, separated by a slash. the predicted missing count in analyse.py assumes independent uniform outcomes after redirection. it is a heuristic that fails badly on the linear rule. no proof of novelty or universal result is implied.
