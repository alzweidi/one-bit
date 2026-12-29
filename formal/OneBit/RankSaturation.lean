import OneBit.Rank

/-! the full reachability threshold and projections. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus

theorem no_whole (B : Box) (p r : Int) (d : Nat)
    (small : min B.w B.h < 2+2*(d:Int)) : c B p r d = 0 := by
  suffices no : whole B p r d = [] by simp [c,no]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s h
  have e := (of_decide_eq_true (List.mem_filter.mp h).2 : Fits B d s)
  unfold Fits at e
  omega

theorem threshold (B : Box) (p r : Int) (L : Nat)
    (hL : min B.w B.h + 2 ≤ (L : Int)) : dimension B p r L = D B p r := by
  have := B.xpos
  have := B.ypos
  have E (i : Nat) (h : i = middle L ∨ i = middle L + 1) :
      timeCount B p r L i = 0 := by
    apply no_whole
    unfold depth
    unfold middle at h
    omega
  simp only [dimension,show L≠0 by omega,show L≠1 by omega,ite_false,
    E _ (Or.inl rfl), E _ (Or.inr rfl)]
  simp

theorem saturation_count (B : Box) (p r : Int) (L : Nat)
    (hL : min B.w B.h + 2 ≤ (L : Int)) :
    Has (Reachable B p r L) (2^D B p r) := by
  rw [←threshold B p r L hL]
  exact finite_rank ..

def observe (K : Box) (x y : Int) (f : Plane) : Plane :=
  proj K (fun i j => f (x+i) (y+j))

def Observed (B K : Box) (p r x y : Int) (L : Nat) (g : Plane) :=
  ∃ f, Reachable B p r L f ∧ observe K x y f = g

theorem observed_sub (B K : Box) (p r x y : Int) (L : Nat) :
    ∀ f, Observed B K p r x y L f → Rect K f := by
  rintro _ ⟨_,_,rfl⟩
  exact proj_rect _ _

end OneBit.Rank
