import OneBit.RankGraph

/-! a constructive range criterion for the two lists of tile parities.
the only consistency condition is equality of the two phase totals. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
open scoped Classical
noncomputable section
local infixl:65 " ⊞ " => plus
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def inner (l : List Site) (f g : Plane) : Bool :=
  folded l (fun s => atSite f s && atSite g s)

theorem inner_form (l : List Site) : Form (inner l) := by
  constructor
  · intro a b
    apply folded_congr
    intro s _
    rw [Bool.and_comm]
  · intro a b c
    simp only [inner,atSite,plus,Bool.and_xor_distrib_left]
    exact folded_add _ (fun s : Site => a s.1 s.2 && b s.1 s.2)
      (fun s : Site => a s.1 s.2 && c s.1 s.2)

theorem inner_unit {P : Site → Prop} {l : List Site} (h : Lists P l)
    {s : Site} (u : P s) (f : Plane) : inner l f (unit s) = atSite f s := by
  unfold inner
  rw [folded_congr (g:=fun t => if t = s then atSite f t else false) (by
      rintro ⟨x,y⟩ _
      simp only [atSite,unit]
      split <;> simp_all),folded_one h.distinct]
  exact ite_eq_left ((h.mem _).mpr u)

theorem labels_arena {P : Site → Prop} {l : List Site} (h : Lists P l) :
    Arena (On P) (inner l) := by
  obtain ⟨m,k,_⟩ := words h
  refine ⟨inner_form _,⟨?_,fun _ _ a b => on_add a b⟩,?_,m,k⟩
  · intro x y u; contradiction
  · intro f a e
    funext x y
    cases v : f x y with
    | false => rfl
    | true =>
      have u := a x y v
      have z := e _ (unit_on u)
      rw [inner_unit h u] at z
      exact v.symm.trans z

def labelsOn (B : Box) (p r : Int) (f : Plane) : Plane :=
  fun x y => if AllTiles B p r (x,y) then f x y else false

def load (B : Box) (p r : Int) (g : Plane) := labelsOn B p r (parity g)

def Charges (B : Box) (p r : Int) (z : Plane) :=
  ∃ g, Rect B g ∧ load B p r g = z

theorem labels_on (B : Box) (p r : Int) (f : Plane) :
    On (AllTiles B p r) (labelsOn B p r f) := by
  intro x y h
  simp [labelsOn] at h; exact h.1

theorem label_at {B : Box} {p r : Int} {s : Site} (h : AllTiles B p r s) (f : Plane) :
    atSite (labelsOn B p r f) s = atSite f s := by
  simp [atSite,labelsOn,h]

theorem load_add (B : Box) (p r : Int) (f g : Plane) :
    load B p r (f ⊞ g) = load B p r f ⊞ load B p r g := by
  funext x y
  simp only [load,labelsOn,parity,plus]
  split
  · ac_rfl
  · rfl

theorem charge_space (B : Box) (p r : Int) : Space (Charges B p r) := by
  constructor
  · exact ⟨Z,(rect_space B).zero,by funext x y; simp [load,labelsOn,parity,Z]⟩
  · rintro _ _ ⟨f,a,rfl⟩ ⟨g,b,rfl⟩
    exact ⟨_,(rect_space B).add _ _ a b,load_add ..⟩

theorem incidence_adjoint {B : Box} {p r : Int} {f g : Plane}
    (a : On (AllTiles B p r) f) (b : Rect B g) :
    inner (both B p r) f (load B p r g) = dot B g (draw B p r f) := by
  apply from_units (both B p r)
    (fun h => inner (both B p r) h (load B p r g) = dot B g (draw B p r h)) _ _ _ f
  · exact fun x y u => ((both_list _ _ _).mem _).mpr (a _ _ u)
  · rw [draw_zero,dot_zero]
    simp [inner,atSite,Z,folded_false]
  · intro x y hx hy
    rw [(inner_form _).symm,(inner_form _).linear,
      (inner_form _).symm _ x,(inner_form _).symm _ y,hx,hy,draw_add,(form B).linear]
  · intro s hs
    have t := ((both_list _ _ _).mem _).mp hs
    rw [(inner_form _).symm,inner_unit (both_list B p r) t,dot_draw t b,load,label_at t]
    rfl

theorem dual_charges (B : Box) (p r : Int) (f : Plane) :
    Dual (inner (both B p r)) (On (AllTiles B p r)) (Charges B p r) f ↔
      On (AllTiles B p r) f ∧ draw B p r f = Z := by
  unfold Dual
  apply and_congr_right
  intro a
  constructor
  · intro h
    apply (arena B).separate _ (proj_rect _ _)
    intro g b
    change dot B (draw B p r f) g = false
    rw [(form B).symm,←incidence_adjoint a b]
    exact h _ ⟨g,b,rfl⟩
  · rintro h _ ⟨g,b,rfl⟩
    rw [incidence_adjoint a b,h,dot_zero]

def balanced (B : Box) (p r : Int) (z : Plane) :=
  folded (origins B p r) (atSite z) = folded (origins B (p+1) (r+1)) (atSite z)

theorem balance_zero (B : Box) (p r : Int) (z : Plane) :
    balanced B p r z ↔ folded (both B p r) (atSite z) = false := by
  have add (l t : List Site) : folded (l ++ t) (atSite z) =
      (folded l (atSite z) ^^ folded t (atSite z)) := by
    induction l with
    | nil => simp [folded]
    | cons a l ih =>
      change (atSite z a ^^ folded (l ++ t) (atSite z)) =
        ((atSite z a ^^ folded l (atSite z)) ^^ _)
      rw [ih,Bool.xor_assoc]
  rw [both,add,balanced]
  exact (show ∀ a b : Bool, a = b ↔ (a ^^ b) = false by decide) _ _

theorem balanced_load {B : Box} {p r : Int} {z : Plane} (h : Charges B p r z) :
    balanced B p r z := by
  let u := labelsOn B p r (fun _ _ => true)
  have a (s : Site) (b : AllTiles B p r s) : atSite u s = true :=
    label_at b _
  have e : draw B p r u = Z := by
    apply rect_ext (B:=B) (proj_rect _ _) (rect_space B).zero
    intro x y k
    rw [proj_at k]
    change (atSite u (base p r x y) ^^ atSite u (base (p+1) (r+1) x y)) = false
    rw [a _ (Or.inl (touch_at _ _ k)),a _ (Or.inr (touch_at _ _ k))]
    rfl
  have v := ((dual_charges B p r u).mpr ⟨labels_on _ _ _ _,e⟩).2 z h
  rw [balance_zero]
  refine Eq.trans ?_ v
  apply folded_congr
  intro s k
  rw [a _ (((both_list _ _ _).mem _).mp k),Bool.true_and]

theorem charges_iff (B : Box) (p r : Int) (z : Plane) :
    Charges B p r z ↔ On (AllTiles B p r) z ∧ balanced B p r z := by
  have sub : ∀ g, Charges B p r g → On (AllTiles B p r) g := by
    rintro _ ⟨_,_,rfl⟩
    exact labels_on _ _ _ _
  constructor
  · exact fun h => ⟨sub _ h,balanced_load h⟩
  · rintro ⟨a,u⟩
    have A := labels_arena (both_list B p r)
    let U := On (AllTiles B p r)
    let D := Dual (inner (both B p r)) U
    have dp (S : Plane → Prop) : Space (D S) := by
      refine ⟨⟨A.space.zero,?_⟩,?_⟩
      · intro x _
        simp [inner,atSite,Z,folded_false]
      · intro f g hf hg
        refine ⟨A.space.add _ _ hf.1 hg.1,?_⟩
        intro x hx
        rw [A.form.symm,A.form.linear,A.form.symm x f,A.form.symm x g,hf.2 _ hx,hg.2 _ hx]
        rfl
    have inc (S : Plane → Prop) (s : ∀ g, S g → U g) : ∀ g, S g → D (D S) g := by
      intro g b
      refine ⟨s _ b,?_⟩
      intro f hf
      rw [A.form.symm]; exact hf.2 _ b
    apply equivalent A (charge_space B p r) (dp (D (Charges B p r))) sub
      (fun _ h => h.1) (inc _ sub)
    · intro f
      constructor
      · exact inc (D _) (fun _ h => h.1) f
      · intro h
        exact ⟨h.1,fun x hx => h.2 _ (inc _ sub _ hx)⟩
    · refine ⟨a,?_⟩
      intro f hf
      have E := connected ((dual_charges _ _ _ _).mp hf).2
      rw [balance_zero] at u
      cases k : first p r f 0 0
      · refine Eq.trans ?_ (folded_false (both B p r))
        apply folded_congr
        intro s hs
        rw [E s (((both_list _ _ _).mem _).mp hs),k,Bool.and_false]
      · refine Eq.trans ?_ u
        apply folded_congr
        intro s hs
        rw [E s (((both_list _ _ _).mem _).mp hs),k,Bool.and_true]

/-- arbitrary prescribed tile sums on both phases are realisable exactly
when their phase totals agree. no off-rectangle values of z are used. -/
theorem prescribed_parities (B : Box) (p r : Int) (z : Plane) :
    (∃ g, Rect B g ∧ ∀ s, AllTiles B p r s → parity g s.1 s.2 = atSite z s) ↔
      balanced B p r z := by
  have e : balanced B p r (labelsOn B p r z) ↔ balanced B p r z := by
    rw [balance_zero,balance_zero]
    have q : folded (both B p r) (atSite (labelsOn B p r z)) =
        folded (both B p r) (atSite z) := by
      apply folded_congr
      intro s hs
      exact label_at (((both_list _ _ _).mem s).mp hs) z
    rw [q]
  constructor
  · rintro ⟨g,h,H⟩
    apply e.mp
    apply balanced_load
    refine ⟨g,h,?_⟩
    funext x y
    simp only [load,labelsOn]
    split
    · rename_i t; exact H _ t
    · rfl
  · intro h
    obtain ⟨g,hg,k⟩ := (charges_iff B p r _).mpr ⟨labels_on _ _ _ _,e.mpr h⟩
    refine ⟨g,hg,?_⟩
    intro s m
    have E := congrArg (fun f => atSite f s) k
    change atSite (labelsOn B p r (parity g)) s = atSite (labelsOn B p r z) s at E
    rw [label_at m,label_at m] at E
    exact E

end
end OneBit.Rank
