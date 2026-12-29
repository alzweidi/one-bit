# the fifth row

on side 768, two flips give the same first four rows. the final two pixels tell them apart. a filled square means the pixel changed.

```text
  nearby       distant

  ■ □ ■ ■      ■ □ ■ ■
  □ ■ □ ■      □ ■ □ ■
  ■ □ ■ □      ■ □ ■ □
  □ ■ □ ■      □ ■ □ ■
  ■ □ □ ■      ■ □ ■ □

   b5a59        b5a5a
```

the nearby source is (−130, 129) at age 637. the distant one is (−254, 255) at age 262. the readout starts at (−2, −2) and the last layer has odd origins. coordinates are relative to the centre. the distant source has to lie outside [−192, 192)².

could a different distant flip match all twenty pixels? [lean rules this out](../formal/OneBit/Odd.lean). every distant flip that matches the first four rows must end in `1010`. changing the age cannot give `1001`.

## an infinite family

take any side `n = 96 × 2^k` with `k ≥ 0`, and put `r = n/6`. each digit below gives a row, most significant bit first.

| region | signed site | age | change |
| --- | --- | ---: | --- |
| outside the readout, inside the central square | (−r−2, r+1) | 5r−3 | `b5a59` |
| outside the central square | (−2r+2, 2r−1) | 2r+6 | `b5a5a` |

the [nearby](../formal/OneBit/OddWitness.lean) and [distant](../formal/OneBit/OddPair.lean) constructions each revisit a window of sixteen triples every time the board doubles. the last few refinements then give the same pair of pictures at every scale. [theorem 8](../paper/one-bit.pdf#page=10) gives both sequences of digits.

the [dyadic replacement theorem](../formal/OneBit/GeneralAll.lean) guarantees agreement from side 512 for this rectangle on powers of two. side 768 is the first member of the family above that threshold. the family contains arbitrarily large multiples of three, so raising the threshold cannot rescue the claim for all multiples of four. other odd factors remain a separate question.

## how many changes are missing?

the following counts come from the experiments. the proof in lean singles out one change.

| side | first return of the test fields and phase | distant | exterior | exterior only |
| ---: | ---: | ---: | ---: | ---: |
| 48 | 96 | 1,836 | 1,912 | 76 |
| 96 | 192 | 1,994 | 2,040 | 46 |
| 128 | 128 | 1,994 | 1,994 | 0 |
| 192 | 384 | 1,994 | 2,040 | 46 |
| 384 | 768 | 1,994 | 2,040 | 46 |
| 512 | 512 | 1,994 | 1,994 | 0 |
| 768 | 1,536 | 1,994 | 2,040 | 46 |
| 1,536 | 3,072 | 1,994 | 2,040 | 46 |
| 3,072 | 6,144 | 1,994 | 2,040 | 46 |

**direct search.** start twenty independent test bits at the readout and propagate them backwards together. each layer is symmetric. at each source the resulting word gives the effect of a flip at that age. once all fields and the phase return, subsequent words repeat. this says nothing about the least period of an arbitrary background.

[python](../scripts/check_nondyadic.py) uses three-neighbour updates and sets. [c++](../src/audit_sizes.cpp) toggles by tile parity and records the strongest region reached by each word. both replay the first missing change forwards on sides 192 and 768. c++ compares every mask's membership on side 96 and its next five doublings.

**doubling calculation.** [a separate program](../scripts/odd_catalogue.py) records the complete set of four-by-four windows of triples at each coarse side. it keeps every applicable source label, including the precise location of a source still inside the coarse readout. the kernel recurrence has period twelve on side three. each doubling adds a time bit, so ages from zero to `4n−1` suffice on side `n` in this family. zero represents a positive return age.

there are 1,489 windows on side 24 and 1,585 on side 48. doubling the latter set reproduces every window and every label. direct enumeration on side 96 agrees. since the same rule advances this set each time, further doublings preserve it. the last two refinements turn a coarse window into a 4 × 5 mask. the sets of masks from coarse sides 24 and 48 already agree, so the calculation gives [the same 46 missing changes](../results/odd-masks.txt) starting at side 96. the [tests](../tests/test_odd_catalogue.py) compare the sets with transposed layers on sides 48, 96 and 192.

## reproduce it

from the project root with python 3.10 or newer and a c++17 compiler on apple silicon, run

```sh
python3 -m unittest discover -s tests -p test_odd_catalogue.py -v
make sizes
build/audit_sizes --extended
```

the last command includes side 3,072. the [proof guide](../formal/README.md) covers the independent lean build.
