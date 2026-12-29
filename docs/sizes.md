# where distance matters

for a 4 × 5 rectangle, the [replacement theorem](../formal/OneBit/GeneralAll.lean) requires a power-of-two side of at least 512. we tested what happens if we drop the power-of-two condition. the rectangular window starts at (−2, −2) in centred coordinates, the last layer has odd origins and ages are positive.

| side | first return of the test fields and phase | distant changes | exterior changes | exterior only |
| ---: | ---: | ---: | ---: | ---: |
| 128 | 128 | 1,994 | 1,994 | 0 |
| 192 | 384 | 1,994 | 2,040 | 46 |
| 384 | 768 | 1,994 | 2,040 | 46 |
| 512 | 512 | 1,994 | 1,994 | 0 |
| 768 | 1,536 | 1,994 | 2,040 | 46 |

here is one of the 46 changes, written as `b5a59` with the top left pixel first. on side 768, flip (−130, 129) at age 637. this source lies inside the central square [−192, 192)² and outside the readout.

```text
■ □ ■ ■
□ ■ □ ■
■ □ ■ □
□ ■ □ ■
■ □ □ ■
```

a forward replay verifies the example. excluding every distant representative takes a separate argument. start twenty independent test bits at the readout and propagate them backwards together. a layer is symmetric, so at each source the twenty-bit word gives the effect of that edit at that age. collect all words from the exterior and from the distant region. a nearby witness only counts as missing if its word is still absent from the distant set after the entire period.

when all twenty fields and the phase return together, the subsequent sequence repeats. this checks every age, even though the search is finite. it says nothing about the least period of an arbitrary background.

run from the project root with python 3.10 or newer and a c++17 compiler.

```sh
make sizes
```

[python](../scripts/check_nondyadic.py) uses three-neighbour updates and sets, with a separate sparse forward replay. [c++](../src/audit_sizes.cpp) toggles by tile parity and stores membership in a table indexed by the twenty-bit word. both check the 4 × 5 counts and the first missing witness on sides 192 and 768. the c++ run includes sides 384 and 512. the python run also checks 4 × 4 on sides 64 and 192.

these are finite computations outside lean. side 768 is a counterexample to the same threshold for arbitrary multiples of four. three examples do not prove that the discrepancy persists through every subsequent doubling.
