import OneBit.RankSaturation

/-! equality of visible sets and projections to smaller rectangles. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus

def perp (B : Box) := Dual (dot B) (Rect B)

section
variable {B : Box} {P Q : Plane → Prop}

theorem perp_space (B : Box) (P : Plane → Prop) : Space (perp B P) := by
  refine ⟨⟨(rect_space B).zero,?_⟩,?_⟩
  · intro f _
    rw [(form B).symm,dot_zero]
  · intro f g hf hg
    refine ⟨(rect_space B).add _ _ hf.1 hg.1,?_⟩
    intro x hx
    rw [(form B).symm,(form B).linear,(form B).symm x f,(form B).symm x g,hf.2 _ hx,hg.2 _ hx]
    rfl

theorem perp_inc (sub : ∀ f, P f → Rect B f) : ∀ f, P f → perp B (perp B P) f := by
  intro f hf
  refine ⟨sub _ hf,?_⟩
  intro g hg
  rw [(form B).symm]
  exact hg.2 _ hf

theorem double_perp (s : Space P) (sub : ∀ f, P f → Rect B f) :
    ∀ f, perp B (perp B P) f → P f := by
  apply equivalent (arena B) s (perp_space B (perp B P)) sub (fun _ h => h.1) (perp_inc sub)
  intro a
  constructor
  · exact perp_inc (P:=perp B P) (fun _ h => h.1) a
  · intro h
    exact ⟨h.1,fun x hx => h.2 _ (perp_inc sub _ hx)⟩

theorem same_image (s : Space P) (t : Space Q)
    (sub : ∀ f, P f → Rect B f) (sub' : ∀ f, Q f → Rect B f)
    (same : ∀ f, perp B P f ↔ perp B Q f) : P = Q := by
  have e : perp B P = perp B Q := funext fun a => propext (same a)
  funext f
  apply propext
  constructor
  · intro h
    apply double_perp t sub'
    rw [←e]; exact perp_inc sub f h
  · intro h
    apply double_perp s sub
    rw [e]; exact perp_inc sub' f h

end

def Span (B : Box) (p r : Int) := Paint B p r (AllTiles B p r)

theorem zero_anchor {B : Box} {g : Plane} (a : Rect B g) (p r : Int) :
    (∀ s, Touch B p r s → parity g s.1 s.2 = false) ↔ layer p r g = g := by
  constructor
  · intro h
    funext x y
    unfold layer
    let u := anchor p x
    let v := anchor r y
    have k : parity g u v = false := by
      cases e : parity g u v with
      | false => rfl
      | true =>
        obtain ⟨i,j⟩ := hit_origin a e
        have tx : (signed B u-p)%2=0 := by rw [signed_parity]; unfold u anchor; omega
        have ty : (signed B v-r)%2=0 := by rw [signed_parity]; unfold v anchor; omega
        have H : Touch B p r (signed B u,signed B v) :=
          ⟨⟨(signed_bounds _ _).1,signed_hits B _ B.xgap i,tx⟩,
           ⟨(signed_bounds _ _).1,signed_hits B _ B.ygap j,ty⟩⟩
        exact e.symm.trans ((parity_signed a.1 u v).symm.trans (h _ H))
    exact (congrArg (fun b => g x y ^^ b) k).trans (Bool.xor_false _)
  · intro h s hs
    have k := congrFun (congrFun h s.1) s.2
    rw [layer,(anchor_zero hs.1.2.2).1,(anchor_zero hs.2.2.2).1] at k
    exact (show ∀ a b : Bool, (a ^^ b) = a → b = false by decide) _ _ k

theorem span_dual (B : Box) (p r : Int) (g : Plane) :
    perp B (Span B p r) g ↔ Rect B g ∧ ∀ i, trajectory p r g i = g := by
  rw [perp,Span,dual_paint (B:=B) (p:=p) (r:=r) (S:=AllTiles B p r) (fun _ h => h)]
  apply and_congr_right
  intro a
  constructor
  · intro h
    have one := (zero_anchor a p r).mp (fun s u => h s (Or.inl u))
    have two := (zero_anchor a (p+1) (r+1)).mp (fun s u => h s (Or.inr u))
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [trajectory,ih]
      by_cases e : i%2=0
      · rw [layer_period p r i 0 _ (by omega)]; simpa using one
      · rw [layer_period p r i 1 _ (by omega)]; simpa using two
  · intro h
    have one : layer p r g = g := by simpa [trajectory] using h 1
    have two : layer (p+1) (r+1) g = g := by
      have e := h 2
      rw [trajectory,h 1] at e
      simpa using e
    rintro s (u|u)
    · exact (zero_anchor a p r).mpr one s u
    · exact (zero_anchor a (p+1) (r+1)).mpr two s u

theorem full_image (B : Box) (p r : Int) (L : Nat)
    (hL : min B.w B.h + 2 ≤ (L:Int)) : Reachable B p r L = Span B p r := by
  apply same_image (reach_space ..) (paint_space ..) (reach_sub _ _ _ _) (paint_sub _ _ _ _)
  intro f
  change _ ↔ perp B (Span B p r) f
  rw [span_dual]
  unfold perp
  rw [dual_reach]
  have len : 2 ≤ L := by have := B.xpos; have := B.ypos; omega
  have E := shifted_iff B.pos B.xgap B.ygap len hL (evolves_trajectory p r f) 0
  simp only [Nat.zero_add] at E
  rw [E,Rect,and_assoc]
  rfl

theorem span_draw (B : Box) (p r : Int) (g : Plane) :
    Span B p r g ↔ ∃ f, draw B p r f = g := by
  classical
  constructor
  · rintro ⟨f,_,e⟩; exact ⟨f,e⟩
  · rintro ⟨f,rfl⟩
    let f' : Plane := fun x y => if AllTiles B p r (x,y) then f x y else false
    refine ⟨f',?_,?_⟩
    · intro x y h; simp [f'] at h; exact h.1
    · apply rect_ext (B:=B) (proj_rect _ _) (proj_rect _ _)
      intro x y h
      change draw B p r f' x y = draw B p r f x y
      rw [draw_at h,draw_at h]
      have q : AllTiles B p r (base p r x y) := Or.inl (touch_at _ _ h)
      have t : AllTiles B p r (base (p+1) (r+1) x y) := Or.inr (touch_at _ _ h)
      have get (s : Site) (a : AllTiles B p r s) : atSite f' s = atSite f s := by
        rcases s with ⟨i,j⟩; simp [atSite,f',a]
      unfold first
      rw [get _ q,get _ t]

def translate (x y : Int) (g : Plane) : Plane := fun i j => g (x+i) (y+j)

theorem observe_draw (B K : Box) (p r x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : x + K.w ≤ B.w) (hh : y + K.h ≤ B.h) (f : Plane) :
    observe K x y (draw B p r f) = draw K (p-x) (r-y) (translate x y f) := by
  apply rect_ext (B:=K) (proj_rect _ _) (proj_rect _ _)
  intro i j h
  have inside' : inside B (x+i,y+j) := by
    simp only [inside,between] at h ⊢
    omega
  change observe K x y (draw B p r f) i j = draw K (p-x) (r-y) (translate x y f) i j
  rw [observe,proj_at h]
  change draw B p r f (x+i) (y+j) = _
  rw [draw_at inside',draw_at h]
  simp only [first,atSite,base,anchor,translate]
  congr 2 <;> omega

theorem projected (B K : Box) (p r x y : Int) (L : Nat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : x + K.w ≤ B.w) (hh : y + K.h ≤ B.h)
    (hL : min B.w B.h + 2 ≤ (L : Int)) :
    Observed B K p r x y L = Span K (p-x) (r-y) := by
  funext g
  apply propext
  simp only [Observed,full_image B p r L hL,span_draw]
  constructor
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨_,(observe_draw B K p r x y hx hy hw hh f).symm⟩
  · rintro ⟨f,rfl⟩
    refine ⟨_,⟨translate (-x) (-y) f,rfl⟩,?_⟩
    rw [observe_draw B K p r x y hx hy hw hh]
    have e : translate x y (translate (-x) (-y) f) = f := by
      funext i j
      simp only [translate]
      congr 1 <;> omega
    rw [e]

theorem project_count (B K : Box) (p r x y : Int) (L : Nat)
    (_hn : B.n = K.n) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : x + K.w ≤ B.w) (hh : y + K.h ≤ B.h)
    (hL : min B.w B.h + 2 ≤ (L : Int)) :
    Has (Observed B K p r x y L) (2^D K (p-x) (r-y)) := by
  rw [projected B K p r x y L hx hy hw hh hL]
  exact D_count ..

end OneBit.Rank
