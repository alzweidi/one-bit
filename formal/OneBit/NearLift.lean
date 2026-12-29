import OneBit.NearCoarse
import OneBit.GeneralField

/-!
append the low age digits to the two matching windows. the spatial
digits for both centres are zero, so the window bounds double exactly.
-/
namespace OneBit.Near
open Wave Geometry General

def Match (N E : Int) (t : Nat) (p : Point) : Prop :=
  3*N ≤ 8*p.x ∧ 8*p.x < 5*N ∧ 0 ≤ p.y ∧ p.y < N ∧ (p.t:Int) < N ∧
    RectEq (-E) 0 (-E) E (field N ⟨0,0,t⟩) (field N p)

def SamePhase (t : Nat) (p : Point) : Prop :=
  p.x%2 = 0 ∧ p.y%2 = 0 ∧ p.t%2 = t%2

theorem lift_match {N E : Int} {t : Nat} {p : Point} (h : Match N E (t/2) p) :
    ∃ r, Match (2*N) (2*E) t r ∧ SamePhase t r := by
  obtain ⟨a,b,c,d,e,rect⟩ := h
  let bit := 4*(t%2)
  have hb : bit < 8 := by unfold bit; omega
  have hi : bit%2 = 0 := by unfold bit; omega
  have hj : bit/2%2 = 0 := by unfold bit; omega
  have hh := rect_child hb rect
  have hz : child ⟨0,0,t/2⟩ bit = ⟨0,0,t⟩ := by
    simp only [child,Point.mk.injEq]
    unfold bit; omega
  rw [hz, hi, hj, Int.natCast_zero, Int.sub_zero, Int.sub_zero, Int.sub_zero,
    Int.mul_zero, show 2 * -E = -(2*E) by omega] at hh
  refine ⟨child p bit, ⟨?_,?_,?_,?_,?_,hh⟩, ?_⟩ <;>
    simp only [SamePhase,child] <;> unfold bit <;> omega

theorem lift_all (k r t : Nat) (ht : (t:Int) < 8 * 2^(3+k) * 2^r) :
    ∃ p, Match (8 * 2^(3+k) * 2^r) (2^r) t p ∧ (0 < r → SamePhase t p) := by
  induction r generalizing t with
  | zero =>
    rw [Int.pow_zero, Int.mul_one] at ht ⊢
    obtain ⟨p,a,b,c,d,e,f⟩ := coarse k t ht
    refine ⟨p,⟨by omega,by omega,c,d,e,?_⟩,by omega⟩
    intro i j il ih jl jh
    simpa only [field, Int.zero_add] using f i j il ih jl jh
  | succ r ih =>
    rw [Int.pow_succ _ r, ← Int.mul_assoc] at ht ⊢
    obtain ⟨p,m,_⟩ := ih (t/2) (by omega)
    obtain ⟨z,v,s⟩ := lift_match (t := t) m
    rw [Int.mul_comm _ 2, Int.mul_comm (2^r:Int) 2]
    exact ⟨z,v,fun _ => s⟩

theorem simultaneous (k n t : Nat)
    (ht : (t:Int) < 4*(2^(5+k)*2^(n+1))) :
    ∃ p, Match (4*(2^(5+k)*2^(n+1))) (2*2^(n+1)) t p ∧ SamePhase t p := by
  have e : (2:Int)^(n+1+1) = 2*2^(n+1) := by
    rw [Int.pow_succ, Int.mul_comm]
  have s : (8:Int)*2^(3+k)*2^(n+1+1) = 4*(2^(5+k)*2^(n+1)) := by
    rw [e, Int.pow_add _ 3 k, Int.pow_add _ 5 k, show (2:Int)^3 = 8 by decide,
      show (2:Int)^5 = 32 by decide]
    simp only [Int.mul_assoc]
    rw [← Int.mul_assoc ((2:Int)^k) 2,
      Int.mul_comm ((2:Int)^k) 2, Int.mul_assoc 2]
    omega
  obtain ⟨p,m,h⟩ := lift_all k (n+1+1) t (s.symm ▸ ht)
  rw [s,e] at m
  exact ⟨p,m,h (by omega)⟩

end OneBit.Near
