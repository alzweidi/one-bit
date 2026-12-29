import OneBit.OddWitness
import OneBit.GeneralAge

/-! a distant source agrees with the exterior witness on the first four rows. -/
namespace OneBit.Odd
open Geometry General Wave Closure

def distantWitness (k : Nat) : Point := ⟨32*2^k-3, -32*2^k, 32*2^k+6⟩

private def fixedWord : Nat := 0x5018100000

/-- digit 1 reaches the word on side six and preserves it at each doubling. -/
private theorem fixed_window (k : Nat) :
    Refine.Window fixedWord (6*2^k) (2*2^k-1) (-2*2^k) (2*2^k) := by
  induction k with
  | zero =>
    have a := Refine.expandWindow _ 1 _ _ _ _ (seed_window 0 (-1) 1) (by decide)
    rw [show expand (seed 0 (-1) 1) 1 2 = fixedWord by decide +kernel] at a
    refine Eq.mp ?_ a
    congr 1 <;> decide
  | succ k ih =>
    have h := Refine.expandWindow _ 1 _ _ _ _ ih (by decide)
    rw [show expand fixedWord 1 2 = fixedWord by decide +kernel] at h
    refine Eq.mp ?_ h
    simp only [Int.pow_succ, Nat.pow_succ]
    congr 1 <;> omega

/-- appending 5, 4, 1 gives a distant representative with fifth row 1010. -/
theorem matching (k : Nat) (u : Grid) :
    let p := distantWitness k
    let m := read (q k) 4 5 p u
    Spatial (q k) p ∧ 0 < p.t ∧ outside (q k) p ∧
    encode m = 0xb5a5a ∧ positive (q k) 4 5 (outside (q k)) u m := by
  have hp : (0:Int) < 2^k := Int.pow_pos (by decide)
  have hs : Spatial (q k) (distantWitness k) := by simp only [Spatial, q, distantWitness]; omega
  have ht : 0 < (distantWitness k).t := by simp only [distantWitness]; omega
  have hf : outside (q k) (distantWitness k) := by simp only [outside, q, distantWitness]; omega
  refine ⟨hs,ht,hf,?_,?attained⟩
  case attained =>
    obtain ⟨xl,xh,yl,yh⟩ := hs
    exact ⟨distantWitness k,xl,xh,yl,yh,ht,hf,rfl⟩
  let a : Point := ⟨8*2^k-1, -8*2^k, 8*2^k+1⟩
  have h : Refine.Window (expand fixedWord 5 2) (4*(6*2^k)) a.x a.y a.t := by
    refine Eq.mp ?_ (Refine.expandWindow _ 5 _ _ _ _ (fixed_window (k+1)) (by decide))
    simp only [a, Int.pow_succ, Nat.pow_succ]
    congr 1 <;> omega
  have he := distant_exterior (w:=4) (h:=5) (by unfold q; omega) (by unfold q; omega) hf
  have suffix : child (child a 4) 1 = distantWitness k := by
    simp only [child, a, distantWitness, Point.mk.injEq]
    omega
  rw [← suffix] at hs he ⊢
  rw [show q k = 4*(6*2^k) by unfold q; omega] at hs ⊢
  rw [← raster_eq (p := a) h (by decide) (by decide) (by omega) hs he u]
  decide +kernel

/-- the high sixteen bits agree, but the last four bits differ. -/
theorem matching_prefix (k : Nat) (u : Grid) :
    let near := encode (read (q k) 4 5 (witness k) u)
    let far := encode (read (q k) 4 5 (distantWitness k) u)
    near / 16 = far / 16 ∧ near % 16 ≠ far % 16 := by
  dsimp only
  rw [(witness_ok k u).2.2.2.2, (matching k u).2.2.2.1]
  decide

end OneBit.Odd
