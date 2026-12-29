# from the tile rule to packed windows

from the project root, with the pinned lean toolchain on the path, run

```sh
(cd formal && lake build OneBit.Refine)
```

this checks [Wave.lean](OneBit/Wave.lean) and [Refine.lean](OneBit/Refine.lean), including their imports. both files use lean’s standard library. the principal results below depend only on `propext`, `Classical.choice` and `Quot.sound`, checked with `#print axioms`. the reference functions are in [Engine.lean](OneBit/Engine.lean). [the table check](OneBit/Kernel.lean) uses these functions for every proposed transition and readout.

## what is proved

`OneBit.Wave.Grid` is a function from two integer coordinates to a boolean. all sums of grids are pointwise xor. `Periodic N` means that both positive axial translations by N preserve the field. this models a torus with every site represented by all its integer lifts. phase false selects even-even tile origins and phase true selects odd-odd origins. each tick adds the parity of each selected tile to its four cells.

| lean results in `OneBit.Wave` | content |
| --- | --- |
| `unchanged`, `crossing`, `recurrence` | the current tiling keeps its parity. the opposite tiling receives the four diagonal neighbours. together these give the second-order wave recurrence. |
| `solution`, `totalSolution`, `reconstruct` | the wave and its accumulated sum are expressed in terms of the initial parities and the field operators F and A. spreading the sum and adding the input reconstructs the entire board. |
| `doubleF`, `doubleA` | both even and odd doubling identities hold for every time on every field. squares are compositions of operators. |
| `period` | for every natural k and either initial phase, every board periodic with side 2^(k+1) returns after that many ticks. this includes side 2. a smaller return time can occur. |
| `deltaUp`, `initial`, `childTable` | an impulse on the doubled torus is an upsampled impulse. the starting triple on side one is (0,0,1). the three spatial parity cases at the two child times agree with the local table in the [second proof](../docs/independent-check.md). |
| `linear`, `emitSingle`, `impulse`, `finalOdd`, `pixel` | for any background board and any even side, the response at an unedited pixel is the two four-corner sums with the specified source reflection and age-dependent corner. the positive-age convention ends with an odd layer. |

## how the period proof works

for m = 2^k, `dyadicStep` identifies `H F_m` with the product of the centred horizontal and vertical differences at displacement m. on a board periodic with side 2m each difference at that displacement vanishes. the proof of `dyadicA` uses this vanishing condition to reduce `A_(2m)` to `F_m` on the board. the separate lemma `halve` shows that `F_m` produces a field periodic with side two. spreading it over a tile therefore gives a field invariant under each unit translation.

the two initial parity fields combine into two pairs of translates of the input restricted to the two checkerboard colours, as proved in `emitPair`. each pair cancels after accumulation and spreading. this proves the return directly on arbitrary boards, without a finite basis enumeration or a binomial-coefficient argument.

## interface to the finite calculation

`OneBit.Refine.Window w N x y t` states that all 16 three-bit fields of w encode the mathematical triples on offsets −1 through 2 from (x,y) at time t. the encoding is `A + 2F + 4G` with G the next F value.

- `startWindow` proves this interpretation for the side-one word at every centre.
- `refinePair` checks `Closure.refineAt` for both time digits at every needed biased offset, including the four-cell xor on odd-odd sites.
- `getPacked` proves that extracting a three-bit value recovers it from the shift-and-or fold when each value is below eight.
- `expandWindow` preserves the interpretation under any of the eight child digits. `expandSix` gives all 36 terminal triples for a 4×4 target.
- `computedOk` gives the four-corner xor for any one of the 16 terminal pixels. `lowCorrect` interprets the two corner bits.

these results concern the mathematical transition and its packed implementation. the outer mask fold, region labels, enumeration of sources and ages, exact set cardinalities, and agreement with the separate python and assembly programs are outside the claims of these two modules. see the other formal modules for additional checks.
