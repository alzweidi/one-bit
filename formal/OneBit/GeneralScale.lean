import OneBit.GeneralFar

/-! choosing the smallest admissible scale for a fixed rectangle. -/
namespace OneBit.General
open Geometry Wave

/-- the exponent of the scale is one more than this index. -/
def least (w h : Int) : Nat := ((max w h).toNat - 1).log2 - 1

def radius (w h : Int) : Int := 2^(least w h+1)

theorem least_iff (w h : Int) (n : Nat) :
    least w h ≤ n ↔ w ≤ 2*2^(n+1) ∧ h ≤ 2*2^(n+1) := by
  have p : 2*(2:Int)^(n+1) = ↑((2:Nat)^(n+2)) := by
    rw [Int.natCast_pow, show ((2:Nat):Int) = 2 by rfl, Int.pow_succ _ (n+1), Int.mul_comm]
  rw [p]
  let z := (max w h).toNat - 1
  have e : z.log2 < n+2 ↔ z < 2^(n+2) := by
    by_cases hz : z = 0
    · simp [hz, Nat.two_pow_pos]
    · exact Nat.log2_lt hz
  change z.log2-1 ≤ n ↔ _
  unfold z at *
  have hpos : (0:Int) < 2^n := Int.pow_pos (by decide)
  omega

theorem radius_fits (w h : Int) :
    2 ≤ radius w h ∧ w ≤ 2*radius w h ∧ h ≤ 2*radius w h :=
  ⟨scale _, (least_iff w h _).mp (Nat.le_refl _)⟩

theorem radius_least (w h : Int) (m : Nat) (hm : (2:Int) ≤ 2^m)
    (ws : w ≤ 2*2^m) (hs : h ≤ 2*2^m) : radius w h ≤ 2^m := by
  cases m with
  | zero => simp at hm
  | succ n =>
    have e := (least_iff _ _ _).mpr ⟨ws,hs⟩
    rcases Nat.eq_or_lt_of_le e with he|he
    · simp [radius,he]
    · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) (by omega))

theorem threshold (b n : Nat) :
    128*(2:Int)^(n+1) ≤ 2^b ↔ 7+(n+1) ≤ b := by
  rw [show (128:Int) = 2^7 by rfl, ← Int.pow_add]
  constructor
  · intro e
    exact Nat.le_of_not_gt fun lt => (Int.not_lt_of_ge e)
      (Int.pow_lt_pow_of_lt (by decide) lt)
  · intro e
    rcases Nat.eq_or_lt_of_le e with he|he
    · rw [he]
      exact Int.le_refl _
    · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) he)

theorem quarter_for (b n : Nat) (hN : 128*(2:Int)^(n+1) ≤ 2^b) :
    ∃ k, (2:Int)^b = 4*quarter k (n+1) ∧ (2:Int)^b / 4 = quarter k (n+1) := by
  have lo := (threshold b n).mp hN
  let k := b-(7+(n+1))
  have hb : b = 7+k+(n+1) := by unfold k; omega
  have e : (2:Int)^b = 4*quarter k (n+1) := by
    rw [side, hb, Int.pow_add, Int.pow_add, show (2:Int)^7 = 128 by rfl]
  exact ⟨k,e,by omega⟩

/-- the same duplicate-free list describes the distant masks for every allowed
    dyadic side and every background. -/
theorem distant (w h : Int) :
    let n := least w h
    (masks n w h).Nodup ∧
    (masks n w h).length ≤ 1417 * (radius w h).toNat^3 ∧
    ∀ b : Nat, 128*radius w h ≤ 2^b → ∀ u : Grid, ∀ m : Mask w h,
      attained ((2:Int)^b/4) w h (outside ((2:Int)^b/4)) u m ↔ m ∈ masks n w h := by
  dsimp only
  obtain ⟨_,ws,hs⟩ := radius_fits w h
  obtain ⟨nd,len,_⟩ := main 0 (least w h) w h Z ws hs
  refine ⟨nd,?_,?_⟩
  · have e : radius w h = ↑((2:Nat)^(least w h+1)) := by simp [radius]
    rw [e, Int.toNat_natCast]
    exact len
  · intro b hb u m
    obtain ⟨k,_,q⟩ := quarter_for b (least w h) hb
    rw [q]
    exact (main k (least w h) w h u ws hs).2.2 m

end OneBit.General
