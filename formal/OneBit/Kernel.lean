import OneBit.Witness

/-! each candidate row has eight successors and eight terminal effects.
    the input table is accepted only after checking the defining equations. -/
namespace OneBit.Table
open Closure

def value (i : Nat) : Nat := (words >>> (48*i)) &&& 0xffffffffffff
def edge (i d : Nat) : Nat := (edges >>> (11*(8*i+d))) &&& 2047
def pixel (i d : Nat) : Nat := (pixels >>> (16*(8*i+d))) &&& 65535

def check (i d : Nat) : Bool :=
  edge i d < size && value (edge i d) == expand (value i) d 2 &&
    pixel i d == readFour (value i) d && pixel i d < 65536

def every (a : Nat) (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p (a+n) && every a p n

def row (i : Nat) : Bool :=
  (i == 0 || value (i-1) < value i) && every 0 (check i) 8

def Valid (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → row i = true

theorem holds {a n : Nat} {p : Nat → Bool} (h : every a p n) (i : Nat)
    (hl : a ≤ i) (hu : i < a+n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : i = a+n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

theorem from_check (a n : Nat) (h : every a row n) : Valid a (a+n) := holds h

theorem joinRows {a b c : Nat} (l : Valid a b) (r : Valid b c) : Valid a c := by
  intro i h j
  by_cases lt : i < b
  · exact l i h lt
  exact r i (by omega) j

theorem start_ok : root < size ∧ value root = start := by decide +kernel

end OneBit.Table
