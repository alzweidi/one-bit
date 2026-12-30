# what lean checks for rectangular readouts

[Rectangles.lean](OneBit/Rectangles.lean) checks the dynamical part of the
[rectangle argument](../docs/rectangles.md) for arbitrary sizes. it also
constructs two descriptions of the possible tile patterns. all proofs use
lean's standard library. there are no finite search certificates in this module.

to check this file with lean 4.37.1 from the repository root, run

```sh
(cd formal && lake env lean OneBit/Rectangles.lean)
```

the namespace is `OneBit.Rectangles`. all grids contain boolean entries, and
addition of bits means xor.

## coordinates and time

translate the top-left cell of the rectangle to the origin. on the integer
lattice, `Supported n w h` allows nonzero cells in the copies of
`[0,w) × [0,h)` translated by integer multiples of `n` in each axis.
`Inset n w h s` allows a nonzero tile sum only at an origin whose four cells
fit inside one such copy after removing `s` cells on all sides. the hypotheses
include two spare rows and columns. `Periodic n` imposes equality across
copies. the support arguments also apply to nonperiodic fields.

at time `i` the two origin parities are `p+i` and `r+i` modulo two. independent
offsets allow both rectangle alignments. for a rectangle starting at `(x,y)`
and initial phase `b`, use `p = b-x` and `r = b-y`.
the dual trajectory runs from the deadline into the past.
`Hidden n w h L v` means that each field from time zero through time `L`
is supported in the rectangle copies.

## checked results

| theorems | statement |
| --- | --- |
| `layer_inverse`, `periodic_layer`, `recurrence` | the update is an involution, preserves even periods and induces the four-neighbour wave equation for tile sums. |
| `boundaryRemoval` | at time `i` every nonzero tile sum fits into each inset of depth `s ≤ min(i,L−1−i)`. the proof treats the gaps between periodic copies explicitly. |
| `oneStep_iff` | at one layer, support of the starting field and absence of nonzero sums on boundary-crossing tiles suffice and are necessary. |
| `middle_iff`, `middle_exists_iff` | for every `L ≥ 2`, the support condition for the full history is equivalent to a condition on the single field at `j+1`, where `j = ⌊(L−1)/2⌋`. its two tile families must fit the prescribed insets at `j` and `j+1`. every periodic field satisfying this condition occurs in a periodic hidden trajectory on an even torus. |
| `noSums`, `saturated`, `shifted_iff` | for `L ≥ min(w,h)+2` and positive dimensions, support during any consecutive `L+1` times is equivalent to support at time zero and a constant trajectory at every time. |
| `sharp`, `six` | on a 10 × 10 torus with a 4 × 8 rectangle and phase zero, a nonconstant test stays supported through time five. every test that stays supported through time six has equal fields at times three and four. |
| `changes_legal` | two forward histories beginning on the same board, with arbitrary outside changes before each layer, differ by a pattern satisfying every internal mixed-parity check. |
| `Raster.tile_span_iff` | a pattern satisfies the checks exactly when it is the xor of tile labels from the two tilings. the function `labels` constructs such a representation. |
| `Raster.decode_encode`, `Raster.encode_decode`, `Raster.legal_coordinates` | a reversible change of coordinates replaces each constrained bottom-right pixel by its square parity. the legal zero-padded images correspond exactly to coordinate arrays with those entries zero. |
| `Raster.dimension` | for width `m+1` and height `n+1`, the count of first-row, first-column and unconstrained interior entries equals the two closed-form touching-tile counts minus one. |

for the sharpness example, the field at time three has ones only at
`(1,2)` and `(1,3)` and their periodic copies. both lie in a single tile of
phase zero. their phase-one tiles have origins `(1,1)` and `(1,3)`,
so both fit inside the one-cell inset. thus the test remains supported
through five steps even though the next layer after time three changes it.

in `Raster.paint`, a tile's label is indexed by its origin plus `(1,1)`.
this allows origins at coordinate `−1`. at each readout cell the two
contributing labels occupy opposite corners of the index square. the parity
of the cell selects the diagonal. `Raster.recovered` constructs labels by
first solving along the edges and at cells with matching coordinate parities.
at each remaining cell the parity check forces its value.

## from hidden tests to the exact edit count

[the finite duality proof](OneBit/RankSpace.lean) sums binary characters in two orders. [the edit map](OneBit/RankEdit.lean) identifies its annihilator with the invisible tests. at the middle time, [the transfer proof](OneBit/Rank.lean) equates the rank with that of the clipped tiles whose sums are forced to vanish. connectedness leaves one relation if all tiles occur and none if any tile is absent. this proves the exact number of admissible masks, including horizons zero and one.

[the saturation proof](OneBit/RankSaturation.lean) specialises the formula at the stated threshold. [projection](OneBit/RankProjection.lean) gives the actual image and the count on any smaller rectangle inside the forbidden one.

[the arithmetic formula](OneBit/RankClosed.lean) counts the whole tiles in each inset by counting possible starts along each axis. the cases on a 10 × 10 torus show how the last phase changes the first deadline that reaches full rank. [the parity criterion](OneBit/RankParity.lean) identifies the legal masks and proves saturation for delayed edits. [the graph proof](OneBit/RankGraph.lean) covers readouts with holes, disconnected readouts and the empty set. [the incidence argument](OneBit/RankBalance.lean) proves that the prescribed tile sums can be realised by a field on the rectangle exactly when their totals agree between the phases.
