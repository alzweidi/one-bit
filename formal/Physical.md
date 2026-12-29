# direct census of the linear rule

run `cd formal && lake env lean OneBit/Physical.lean` from the project root using the pinned lean toolchain. this standalone module imports only `Std`. no files from the numerical experiments enter the computation. the proof declarations use ordinary lean tactics and kernel reduction. the two final `#guard` commands are executable regression tests.

## model

a site at column x, row y occupies word `x + Ny` of a natural number. each word holds 16 bits, one per target cell. in the centred 4 × 4 readout, row r and column c use bit 15 − 4r − c. the initial field stores the corresponding unit vectors in the readout and zero elsewhere.

a horizontal swap H and a vertical swap V exchange neighbouring sites of one tiling, including the wraps on odd layers. the output H(v) xor V(v xor H(v)) uses the horizontal, vertical and diagonal neighbours in the tile. the theorem `block_transpose` checks the self-adjointness of this four-cell matrix over the binary field. thus applying layers in reverse order to the 16 unit vectors gives, at every possible source, the readout change caused by one edit there. the last forward layer has odd origins. `one_tick` distinguishes the two phase choices on a boundary pixel.

for ages 1 through N, `census` takes the union of the effect sets over enabled sites. distant sites lie outside the half-open central square from N/4 to 3N/4 in both coordinates. exterior sites lie outside the 4 × 4 readout. an effect of zero means that a legal edit leaves the readout unchanged. a zero-valued disabled region contributes no effect. theorems `rolls` and `periodic` show that the transposed fields for these four sizes repeat after N layers, so later ages add no new effects.

## results and trust boundary

| side | distant | exterior |
| ---: | ---: | ---: |
| 8 | 129 | 129 |
| 16 | 441 | 607 |
| 32 | 1,011 | 1,027 |
| 64 | 1,147 | 1,147 |

- `smaller`, `census64` and `cardinalities` check these counts. at side 64 the two complete sets agree. `count_spec` proves the bit counter equals the length of the filtered range.
- `allowed_spec` identifies each bit of the parity set with four explicit even-parity equations. `pairs_spec` proves the meaning of the bit-parallel xor computation. `two_edits` combines them into an equivalence for each of the 65,536 masks. precisely 4,096 satisfy all four equations. the all-ones mask needs two edits. zero is already in the single-edit set, so the pairwise set represents at most two edits. `xor_closed` shows that further xors preserve the checks.
- `family_count` counts the four-permutation assignments and those satisfying pointwise disagreement on every edge of the two-bit square. summing the square of the number of common neighbours over ordered opposite vertices gives 7,704 out of 331,776. the reduction from the block-rule family to this graph condition is the mathematical argument in [the project notes](../docs/argument.md#3-a-family-with-a-provable-delay-after-splitting).
- the scalar replay uses site-by-site tile updates and set insertion. the guards compare all distant 4 × 4 masks with the packed computation on each side. further guards check 1,988, 3,238, 4,634, 6,305 and 13,589 distant effects on side 64 for the centred 4 × 5, 5 × 5, 5 × 6, 6 × 6 and 8 × 8 readouts respectively.

the finite theorems concern the displayed packed definitions. this module does not prove a general refinement theorem from bit shifts and source masks to an independently defined grid. the scalar comparison checks those implementation choices by executing a second representation. the larger readout counts are tests only. the [general four-by-four proof](OneBit/GeneralFour.lean) connects the complete list with actual histories for every larger dyadic side.
