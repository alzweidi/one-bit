import OneBit.OddSeed
import OneBit.OddRead

/-! a stationary window along one ray of the refinement tree. -/
namespace OneBit.Odd
open Geometry General Wave Closure

/-- the quarter side of a board of side 96 times a power of two. -/
def q (k : Nat) : Int := 24*2^k

/-- the source is reflected, so the physical coordinates are (-x-1,-y-1). -/
def witness (k : Nat) : Point := ⟨16*2^k+1, -16*2^k-2, 80*2^k-3⟩

private def focus (k : Nat) : Point := ⟨4*2^k, -4*2^k-1, 20*2^k-1⟩

private def word : Nat := 0x4010040000

/-- digit 6 appends (0,1,1) to (x,y,t) without changing the window. -/
private theorem double {N x y : Int} {t : Nat} (h : Refine.Window word N x y t) :
    Refine.Window word (2*N) (2*x) (2*y+1) (2*t+1) := by
  have h' := Refine.expandWindow _ 6 _ _ _ _ h (by decide)
  rw [show expand word 6 2 = word by decide +kernel, show (↑(6%2:Nat):Int) = 0 by rfl,
    Int.add_zero] at h'
  exact h'

/-- digit 1 reaches the fixed word at side 6. two more doublings give side 24. -/
private theorem focus_window (k : Nat) :
    Refine.Window word (4*(6*2^k)) (focus k).x (focus k).y (focus k).t := by
  induction k with
  | zero =>
    have start := Refine.expandWindow _ 1 _ _ _ _ (seed_window 0 (-1) 2) (by decide)
    rw [show expand (seed 0 (-1) 2) 1 2 = word by decide +kernel] at start
    have init := double (double start)
    refine Eq.mp ?_ init
    congr 1 <;> decide
  | succ k ih =>
    have := Nat.two_pow_pos k
    refine Eq.mp ?_ (double ih)
    simp only [focus, Int.pow_succ, Nat.pow_succ]
    congr 1 <;> omega

/-- the last two digits determine the same twenty pixels at every scale. -/
theorem witness_ok (k : Nat) (u : Grid) :
    Spatial (q k) (witness k) ∧ 0 < (witness k).t ∧ exterior 4 5 (witness k) ∧
    ¬outside (q k) (witness k) ∧ encode (read (q k) 4 5 (witness k) u) = 0xb5a59 := by
  have hp : (0:Int) < 2^k := Int.pow_pos (by decide)
  have ht := Nat.two_pow_pos k
  have hs : Spatial (q k) (witness k) := by simp only [Spatial, q, witness]; omega
  have he : exterior 4 5 (witness k) := by rw [ext_iff]; simp only [witness]; omega
  have near : ¬outside (q k) (witness k) := by simp only [outside, q, witness]; omega
  refine ⟨hs, by simp only [witness]; omega, he, near, ?_⟩
  have suffix : child (child (focus k) 2) 5 = witness k := by
    simp only [child, focus, witness, Point.mk.injEq]
    omega
  have scale : q k = 4*(6*2^k) := by unfold q; omega
  rw [← suffix] at hs he ⊢
  rw [scale] at hs ⊢
  rw [← raster_eq (p := focus k) (focus_window k) (by decide) (by decide) (by omega) hs he u]
  decide +kernel

end OneBit.Odd
