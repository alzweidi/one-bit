import OneBit.RankSaturation

/-!
a rank computation uses coordinates relative to the top-left readout cell.
translate the square into the centred coordinates of the wave calculation.
-/
namespace OneBit.Asymptotic
open Wave Rank

def shift (s : Int) (g : Grid) : Grid := fun x y => g (x+s/2) (y+s/2)

private theorem anchor_shift (s t x : Int) :
    Rectangles.anchor (s/2+t) (x+s/2) = x-(x-t)%2+s/2 := by
  unfold Rectangles.anchor
  omega

private theorem parity_shift (s x y : Int) (g : Grid) :
    Rectangles.parity g (x+s/2) (y+s/2) = tile (shift s g) x y := by
  simp only [Rectangles.parity, tile, shift, show x+s/2+1 = x+1+s/2 by omega,
    show y+s/2+1 = y+1+s/2 by omega, Bool.xor_assoc]

private theorem parity_eq (x t : Int) : odd x = odd t ↔ (x-t)%2 = 0 := by
  apply Iff.trans Bool.eq_iff_iff
  simp only [odd, beq_iff_eq]
  omega

theorem tick_shift (s t : Int) (g : Grid) :
    shift s (Rectangles.layer (s/2+t) (s/2+t) g) = tick (odd t) (shift s g) := by
  funext x y
  change (g (x+s/2) (y+s/2) ^^ Rectangles.parity g _ _) = _
  simp only [anchor_shift, parity_shift, tick, plus, spread, emit, parity_eq]
  rcases show (x-t)%2 = 0 ∨ (x-t)%2 = 1 by omega with a|a <;>
    rcases show (y-t)%2 = 0 ∨ (y-t)%2 = 1 by omega with b|b <;>
      simp [a,b,show (x-1-t)%2 = 1-(x-t)%2 by omega,
        show (y-1-t)%2 = 1-(y-t)%2 by omega, shift]

/-- a single signed representative for the reflected source. -/
def address (q s x : Int) : Int :=
  if s/2-x-1 < -2*q then s/2-x-1+4*q else s/2-x-1

theorem address_bounds {q s x : Int} (hs : 1 ≤ s) (gap : s+2 ≤ 4*q)
    (hx : 0 ≤ x ∧ x < 4*q) : -2*q ≤ address q s x ∧ address q s x < 2*q := by
  unfold address
  split <;> omega

theorem address_inside {q s x : Int} (hx : 0 ≤ x ∧ x < 4*q)
    (h : -(s/2) ≤ -address q s x - 1 ∧ -address q s x - 1 < (s+1)/2) :
    0 ≤ x ∧ x < s := by
  unfold address at h
  split at h <;> omega

theorem address_mod {q s x : Int} (hx : 0 ≤ x ∧ x < 4*q) (a : Int) :
    (a+s/2)%(4*q) = x ↔ (a-(-address q s x-1))%(4*q) = 0 := by
  have e : (a+s/2)%(4*q) = x ↔ (a+s/2-x)%(4*q) = 0 := by
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt hx.1 hx.2]
  rw [e]
  unfold address
  split
  · rw [show a-(-(s/2-x-1+4*q)-1) = a+s/2-x+4*q by omega, Int.add_emod_right]
  · rw [show a-(-(s/2-x-1)-1) = a+s/2-x by omega]

theorem shift_unit {B : Box} {q s : Int} (side : B.n = 4*q)
    {x y : Int} (h : Rank.InBoard B (x,y)) :
    shift s (Rank.lift B (Rank.unit (x,y))) =
      move (-address q s x-1) (-address q s y-1) (Wave.delta (4*q)) := by
  have hx := h.1
  have hy := h.2
  simp only [Rank.between, side] at hx hy
  funext a b
  simp only [shift,Rank.lift,Rank.unit,side,Prod.mk.injEq, address_mod (s:=s) hx,
    address_mod (s:=s) hy, move,Wave.delta]

end OneBit.Asymptotic
