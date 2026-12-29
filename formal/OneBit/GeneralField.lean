import OneBit.General

/-! direct refinement of fields indexed by offsets from the reflected source. -/
namespace OneBit.General
open Geometry Wave

abbrev Field := Int → Int → Triple

def field (N : Int) (p : Point) : Field :=
  fun i j => triple N p.t (p.x+i) (p.y+j)

def RectEq (xl xh yl yh : Int) (f g : Field) : Prop :=
  ∀ i j, xl ≤ i → i ≤ xh → yl ≤ j → j ≤ yh → f i j = g i j

/-- both time digits at a position measured from the doubled parent centre. -/
def finePair (u : Field) (x y : Int) : Triple × Triple :=
  let i := x/2
  let j := y/2
  if odd x = false ∧ odd y = false then
    let f := (u i j).2.1
    let g := (u i j).2.2
    ((f, false, f ^^ g), (g, f ^^ g, false))
  else if odd x = true ∧ odd y = true then
    let r := (x+1)/2
    let s := (y+1)/2
    let z := Refine.both (Refine.both (u i j) (u r j)) (Refine.both (u i s) (u r s))
    ((z.1, z.2.1, false), (z.1, false, z.2.2))
  else ((false, false, false), (false, false, false))

def refineField (u : Field) (d : Nat) : Field := fun i j =>
  let z := finePair u (i+↑(d%2)) (j+↑(d/2%2))
  if d/4 = 0 then z.1 else z.2

theorem children_eq (N : Int) (p : Point) (x y : Int) :
    children N p.t (2*p.x+x) (2*p.y+y) = finePair (field N p) x y := by
  have half (a b : Int) : (2*a+b)/2 = a+b/2 := by omega
  have parity (a b : Int) : odd (2*a+b) = odd b := by
    simp only [odd]
    rw [show (2*a+b)%2 = b%2 by omega]
  simp only [children, finePair, half, parity]
  split
  · rfl
  · split
    · rename_i o
      simp only [odd, beq_iff_eq] at o
      rw [show (x+1)/2=x/2+1 by omega, show (y+1)/2=y/2+1 by omega]
      simp only [Refine.both, field, triple, tile, Int.add_assoc]
    · rfl

theorem refine_eq (N : Int) (p : Point) (d : Nat) (hd : d < 8) :
    field (2*N) (child p d) = refineField (field N p) d := by
  funext i j
  simp only [refineField, ← children_eq, ← childTable, field, child]
  rw [show 2*p.x+↑(d%2)+i = 2*p.x+(i+↑(d%2)) by omega,
      show 2*p.y+↑(d/2%2)+j = 2*p.y+(j+↑(d/2%2)) by omega]
  rcases show d/4 = 0 ∨ d/4 = 1 by omega with h|h <;> simp [h]

theorem rect_refine {xl xh yl yh : Int} {f g : Field} (d : Nat)
    (h : RectEq xl xh yl yh f g) :
    RectEq (2*xl-↑(d%2)) (2*xh-↑(d%2)) (2*yl-↑(d/2%2)) (2*yh-↑(d/2%2))
      (refineField f d) (refineField g d) := by
  intro i j il ih jl jh
  let x := i+↑(d%2)
  let y := j+↑(d/2%2)
  have a := h (x/2) (y/2) (by unfold x; omega) (by unfold x; omega)
    (by unfold y; omega) (by unfold y; omega)
  have b := h ((x+1)/2) (y/2) (by unfold x; omega) (by unfold x; omega)
    (by unfold y; omega) (by unfold y; omega)
  have c := h (x/2) ((y+1)/2) (by unfold x; omega) (by unfold x; omega)
    (by unfold y; omega) (by unfold y; omega)
  have e := h ((x+1)/2) ((y+1)/2) (by unfold x; omega) (by unfold x; omega)
    (by unfold y; omega) (by unfold y; omega)
  simp only [refineField, finePair]
  rw [a,b,c,e]

theorem rect_child {N M xl xh yl yh : Int} {p r : Point} {d : Nat} (hd : d < 8)
    (h : RectEq xl xh yl yh (field N p) (field M r)) :
    RectEq (2*xl-↑(d%2)) (2*xh-↑(d%2)) (2*yl-↑(d/2%2)) (2*yh-↑(d/2%2))
      (field (2*N) (child p d)) (field (2*M) (child r d)) := by
  rw [refine_eq N p d hd, refine_eq M r d hd]
  exact rect_refine d h

end OneBit.General
