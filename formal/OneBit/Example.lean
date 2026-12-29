import OneBit.Physical

namespace OneBit.Example
open Physical

/-- read one of the 16-bit site words in the transposed side-64 field.
coordinates here are unsigned memory indices, with the centre at (32,32). -/
def witness (x y t : Nat) := (pull 64 t >>> (16*(64*y+x))) &&& 65535

theorem figure :
    witness 49 48 18 = 0x0655 ∧ witness 14 48 21 = 0xF9AA ∧
    witness 49 48 18 ^^^ witness 14 48 21 = 0xFFFF ∧
    (distant 6).testBit 0xFFFF = false := by
  refine ⟨?_,?_,?_,census64.2.2.2.1⟩ <;> decide +kernel

end OneBit.Example
