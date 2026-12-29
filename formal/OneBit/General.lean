import OneBit.Geometry
import OneBit.Readout

/-! rectangular observations of the alternating parity rule. -/
namespace OneBit.General
open Geometry Wave Readout

def inside (w a : Int) : Prop := -(w/2) ≤ a ∧ a < (w+1)/2

/-- coordinates in a point are the reflected source coordinates. -/
def exterior (w h : Int) (p : Point) : Prop :=
  ¬(inside w (-p.x-1) ∧ inside h (-p.y-1))

abbrev Mask (w h : Int) := {a : Int // inside w a} → {b : Int // inside h b} → Bool

def read (q w h : Int) (p : Point) (u : Grid) : Mask w h :=
  fun a b => difference (4*q) p.x p.y p.t u a.val b.val

def attained (q w h : Int) (region : Point → Prop) (u : Grid) (m : Mask w h) : Prop :=
  ∃ p, valid q p ∧ region p ∧ read q w h p u = m

theorem ext_iff (w h : Int) (p : Point) :
    exterior w h p ↔ p.x < -((w+1)/2) ∨ w/2 ≤ p.x ∨ p.y < -((h+1)/2) ∨ h/2 ≤ p.y := by
  unfold exterior inside
  omega

theorem distant_exterior {q w h : Int} {p : Point} (ws : w ≤ 2*q) (hs : h ≤ 2*q)
    (far : outside q p) : exterior w h p := by
  unfold outside at far
  rw [ext_iff]
  omega

theorem small_mod (x n : Int) (lo : -n < x) (hi : x < n) (h : x % n = 0) : x = 0 := by
  by_cases e : x < 0
  · have hx : (x+n) % n = 0 := by simp [h]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hx
    omega
  · rwa [Int.emod_eq_of_lt (by omega) hi] at h

theorem clears {q w h : Int} {p : Point} (ws : w ≤ 2*q) (hs : h ≤ 2*q)
    (vp : valid q p) (ext : exterior w h p) {a b : Int} (ha : inside w a) (hb : inside h b) :
    move (-p.x-1) (-p.y-1) (delta (4*q)) a b = false := by
  simp only [move, delta, decide_eq_false_iff_not]
  rintro ⟨x,y⟩
  unfold valid at vp
  unfold exterior inside at *
  have hx := small_mod _ _ (by omega) (by omega) x
  have hy := small_mod _ _ (by omega) (by omega) y
  omega

end OneBit.General
