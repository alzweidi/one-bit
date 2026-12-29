import OneBit.OddWitness
import OneBit.OddCover
import OneBit.OddAvoid
import OneBit.GeneralAge

/-! on sides 96, 192, 384, ... a fifth row separates exterior and distant
    one-edit changes. the two events being compared may have different ages. -/
namespace OneBit.Odd
open Geometry General Wave

/-- a distant flip matching the first four rows has only one possible fifth row. -/
theorem distant_fifth (k : Nat) (u : Grid) {p : Point} (v : Spatial (q k) p)
    (far : outside (q k) p) (pre : encode (read (q k) 4 5 p u) / 16 = 0xb5a5) :
    encode (read (q k) 4 5 p u) = 0xb5a5a := by
  have hp : (0:Int) < 2^k := Int.pow_pos (by decide)
  have scale : q k = 4*(6*2^k) := by unfold q; omega
  rw [scale] at v far pre ⊢
  have ext := distant_exterior (w:=4) (h:=5) (by omega) (by omega) far
  have h := v
  rw [show (4:Int)*(6*2^k) = 2*(2*(6*2^k)) by omega] at h far
  obtain ⟨b,e,vb,fb,he,rfl⟩ := parent h far
  obtain ⟨a,d,va,fa,hd,rfl⟩ := parent vb fb
  obtain ⟨i,hi,win⟩ := distant_window k va fa
  exact forced_row hi win hd he (by omega) v ext u pre

theorem excluded (k : Nat) (u : Grid) {m : Mask 4 5} (code : encode m = 0xb5a59) :
    ¬positive (q k) 4 5 (outside (q k)) u m := by
  rintro ⟨p,l,r,b,t,_,far,rfl⟩
  have forced := distant_fifth k u ⟨l,r,b,t⟩ far (by rw [code])
  rw [code] at forced
  contradiction

/-- a single mask lies in the exterior catalogue and outside the distant one. -/
theorem counterexample (k : Nat) (u : Grid) :
    ∃ m : Mask 4 5, encode m = 0xb5a59 ∧
      positive (q k) 4 5 (exterior 4 5) u m ∧ ¬positive (q k) 4 5 (outside (q k)) u m := by
  obtain ⟨⟨l,r,b,t⟩,age,ext,_,code⟩ := witness_ok k u
  exact ⟨_,code,⟨_,l,r,b,t,age,ext,rfl⟩,excluded k u code⟩

/-- side 768 has quarter side 192. reflection sends (129,-130) to (-130,129). -/
theorem side768 (u : Grid) :
    let p : Point := ⟨129,-130,637⟩
    let m := read 192 4 5 p u
    Spatial 192 p ∧ exterior 4 5 p ∧ ¬outside 192 p ∧
    encode m = 0xb5a59 ∧ positive 192 4 5 (exterior 4 5) u m ∧
    ¬positive 192 4 5 (outside 192) u m := by
  obtain ⟨v,age,ext,near,code⟩ := witness_ok 3 u
  obtain ⟨l,r,b,t⟩ := v
  exact ⟨⟨l,r,b,t⟩,ext,near,code,⟨witness 3,l,r,b,t,age,ext,rfl⟩,excluded 3 u code⟩

private theorem residue (n : Nat) : ((2:Int)^n)%3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

theorem non_dyadic (k n : Nat) : 4*q k ≠ (2:Int)^n := by
  have := residue n
  unfold q
  omega

/-- for any proposed threshold there is a larger non-dyadic counterexample,
    simultaneously for every initial grid. -/
theorem unbounded (bound : Nat) :
    ∃ r : Int, (bound:Int) < 4*r ∧ (∀ n : Nat, 4*r ≠ (2:Int)^n) ∧
      ∀ u : Grid, ∃ m : Mask 4 5, encode m = 0xb5a59 ∧
        positive r 4 5 (exterior 4 5) u m ∧ ¬positive r 4 5 (outside r) u m := by
  refine ⟨q bound, ?_, non_dyadic bound, counterexample bound⟩
  have h : (bound:Int) < 2^bound := by
    induction bound with
    | zero => decide
    | succ n ih => rw [Int.pow_succ]; omega
  unfold q
  omega

end OneBit.Odd
