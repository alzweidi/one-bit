import OneBit.RankCount

/-! tile parity is the dual of one clipped indicator. the signed
representative -1 handles both periodic seams explicitly. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus

def tileWord (B : Box) (s : Site) :=
  pulse B s.1 s.2 ⊞ pulse B (s.1+1) s.2 ⊞
  pulse B s.1 (s.2+1) ⊞ pulse B (s.1+1) (s.2+1)

theorem signed_eq {n a x : Int} (a₀ : -1 ≤ a) (a₁ : a+1 < n)
    (x₀ : -1 ≤ x) (x₁ : x+1 < n) : x%n = a%n ↔ x = a := by
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have h : (x+1)%n = (a+1)%n := by rw [Int.add_emod x,e,←Int.add_emod]
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ x+1) x₁,Int.emod_eq_of_lt (by omega) a₁] at h
  omega

theorem pulse_at {B : Box} {x y : Int} (h : inside B (x,y)) (a b : Int)
    (ax : -1 ≤ a) (ay : -1 ≤ b) (bx : a ≤ B.w) (by' : b ≤ B.h) :
    pulse B a b x y = decide (x = a ∧ y = b) := by
  have := B.xgap
  have := B.ygap
  simp only [inside,between] at h
  simp only [pulse,delta,lift,unit,decide_eq_decide,Prod.mk.injEq]
  rw [signed_eq ax (by omega : a+1 < B.n) (by omega : -1 ≤ x) (by omega),
    signed_eq ay (by omega : b+1 < B.n) (by omega : -1 ≤ y) (by omega)]

theorem tile_at {B : Box} {s : Site} {p r x y : Int}
    (h : Touch B p r s) (v : inside B (x,y)) :
    tileWord B s x y = decide (base p r x y = s) := by
  rcases s with ⟨a,b⟩
  simp only [Touch,touches] at h
  simp only [tileWord,plus]
  rw [pulse_at v a b (by omega) (by omega) (by omega) (by omega),
      pulse_at v (a+1) b (by omega) (by omega) (by omega) (by omega),
      pulse_at v a (b+1) (by omega) (by omega) (by omega) (by omega),
      pulse_at v (a+1) (b+1) (by omega) (by omega) (by omega) (by omega)]
  have H : base p r x y = (a,b) ↔ (x = a ∨ x = a+1) ∧ (y = b ∨ y = b+1) := by
    simp only [base,Prod.mk.injEq,anchor]
    omega
  simp only [H]
  by_cases i : x = a <;> by_cases j : x = a+1 <;>
    by_cases k : y = b <;> by_cases l : y = b+1 <;>
    first | omega | simp [i,j,k,l,show a ≠ a+1 by omega,show a+1 ≠ a by omega,show b ≠ b+1 by omega,show b+1 ≠ b by omega]

theorem unit_draw {B : Box} {s : Site} {p r : Int} (h : AllTiles B p r s) :
    draw B p r (unit s) = proj B (tileWord B s) := by
  refine rect_ext (proj_rect _ _) (proj_rect _ _) ?_
  intro x y v
  rw [proj_at v,draw_at v]
  have a := touch_at p r v
  have b := touch_at (p+1) (r+1) v
  have u : first p r (unit s) x y = decide (base p r x y = s) := rfl
  have t : first (p+1) (r+1) (unit s) x y = decide (base (p+1) (r+1) x y = s) := rfl
  simp only [u,t]
  rcases h with h|h
  · have e : base (p+1) (r+1) x y ≠ s := by rintro rfl; exact no_both h b
    simp [tile_at h v,e]
  · have e : base p r x y ≠ s := by rintro rfl; exact no_both a h
    simp [tile_at h v,e]

theorem dot_draw {B : Box} {s : Site} {p r : Int} {g : Plane}
    (h : AllTiles B p r s) (hg : Rect B g) :
    dot B g (draw B p r (unit s)) = parity g s.1 s.2 := by
  rw [unit_draw h,dot_restrict hg]
  simp only [tileWord,(form B).linear,dot_at hg.1,parity]

theorem from_units (L : List Site) (A : Plane → Prop) (zero : A Z)
    (add : ∀ f g, A f → A g → A (f ⊞ g)) (one : ∀ s ∈ L, A (unit s)) :
    ∀ f, On (· ∈ L) f → A f := by
  induction L with
  | nil =>
    intro f h
    have e : f = Z := by
      funext x y
      cases v : f x y with
      | false => rfl
      | true => exact False.elim (by simpa using h x y v)
    rwa [e]
  | cons s l ih =>
    intro f hf
    have small := ih (by intro a ha; exact one a (by simp [ha]))
    cases e : f s.1 s.2 with
    | false =>
      apply small
      intro x y h
      apply (List.mem_cons.mp (hf _ _ h)).resolve_left
      rintro e'
      subst s
      exact Bool.false_ne_true (e.symm.trans h)
    | true =>
      have m : On (· ∈ l) (f ⊞ unit s) := by
        intro x y h
        by_cases u : (x,y)=s
        · subst s; simp [plus,unit,e] at h
        · have t : f x y = true := by simpa [plus,unit,u] using h
          exact (List.mem_cons.mp (hf _ _ t)).resolve_left u
      simpa using add _ _ (small _ m) (one s (by simp))

theorem dual_paint {B : Box} {p r : Int} {S : Site → Prop}
    (sub : ∀ s, S s → AllTiles B p r s) (g : Plane) :
    Dual (dot B) (Rect B) (Paint B p r S) g ↔ Rect B g ∧
      ∀ s, S s → parity g s.1 s.2 = false := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    intro s hs
    rw [←dot_draw (sub _ hs) a]
    exact h _ ⟨_,unit_on hs,rfl⟩
  · rintro ⟨a,h⟩
    refine ⟨a,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨l,H⟩ := (both_list B p r).sub sub
    apply from_units l (fun f => dot B g (draw B p r f) = false) _ _ _ f
    · exact fun x y u => (H.mem _).mpr (hf _ _ u)
    · rw [draw_zero,dot_zero]
    · intro u v hu hv; rw [draw_add,(form _).linear,hu,hv]; rfl
    · intro s hs
      have t := (H.mem _).mp hs
      rw [dot_draw (sub _ t) a,h s t]

def signed (B : Box) (x : Int) := (x+1)%B.n - 1

theorem signed_mod (B : Box) (x : Int) : signed B x%B.n = x%B.n := by
  rw [signed,Int.sub_emod,Int.emod_emod,←Int.sub_emod,Int.add_sub_cancel]

theorem signed_parity (B : Box) (p x : Int) : (signed B x-p)%2 = (x-p)%2 := by
  have v := Int.emod_emod_of_dvd (x+1) (Int.dvd_of_emod_eq_zero B.even)
  unfold signed
  omega

theorem signed_bounds (B : Box) (x : Int) : -1 ≤ signed B x ∧ signed B x+1 < B.n := by
  have ⟨a,b⟩ := inMod B (x+1)
  unfold signed
  omega

theorem signed_hits {w : Int} (B : Box) (x : Int) (gap : w+2 ≤ B.n)
    (h : Cell B.n w x ∨ Cell B.n w (x+1)) : signed B x < w := by
  rcases h with h|h
  · rw [cell_iff B.pos gap] at h
    have z := inMod B x
    have k : (x+1)%B.n=x%B.n+1 := by
      unfold between at z
      have e : (x+1)%B.n=(x%B.n+1)%B.n := by
        rw [Int.add_emod x,Int.add_emod (x%B.n) 1,Int.emod_emod]
      rw [e, Int.emod_eq_of_lt (by omega : 0 ≤ x%B.n+1) (by omega)]
    unfold signed; omega
  · rw [cell_iff B.pos gap] at h
    unfold signed; omega

theorem fits_edge {w x : Int} (B : Box) (gap : w+2 ≤ B.n) (_hw : 1 ≤ w) (d : Nat)
    (x0 : -1 ≤ x) (x1 : x < w) : Edge B.n w d x ↔ ↑d ≤ x ∧ x+2+d ≤ w := by
  rw [edge_iff B.pos gap (by omega)]
  by_cases t : 0 ≤ x
  · rw [Int.emod_eq_of_lt t (by omega)]
  · have y : x % B.n = x+B.n := by
      have q : (x+B.n) % B.n = x % B.n := by simp
      rw [Int.emod_eq_of_lt (by omega : 0 ≤ x+B.n) (by omega)] at q
      exact q.symm
    omega

theorem parity_signed {B : Box} {g : Plane} (u : Periodic B.n g) (x y : Int) :
    parity g (signed B x) (signed B y) = parity g x y := by
  have get (a b : Int) :
      g (signed B a) (signed B b) = g a b := by
    rw [←per_mod u (signed B a) (signed B b),signed_mod,signed_mod,per_mod u]
  have e (x : Int) : signed B x+1 = (x+1)%B.n := by simp [signed]
  have ex (y : Int) : g (signed B x + 1) (signed B y) = g (x+1) y := by
    rw [e,←per_mod u ((x+1)%B.n) (signed B y),Int.emod_emod,signed_mod,per_mod u]
  have ey : g (signed B x) (signed B y+1) = g x (y+1) := by
    rw [e,←per_mod u (signed B x) ((y+1)%B.n),Int.emod_emod,signed_mod,per_mod u]
  rw [parity,parity,get,ex,ey,e,e,per_mod u]

theorem hit_origin {B : Box} {g : Plane} (h : Rect B g) {x y : Int}
    (q : parity g x y = true) :
    (Cell B.n B.w x ∨ Cell B.n B.w (x+1)) ∧ (Cell B.n B.h y ∨ Cell B.n B.h (y+1)) := by
  have u : g x y = true ∨ g (x+1) y = true ∨
      g x (y+1) = true ∨ g (x+1) (y+1) = true := by
    unfold parity at q
    cases A : g x y <;> cases C : g (x+1) y <;>
      cases M : g x (y+1) <;> cases N : g (x+1) (y+1) <;>
      simp_all only [or_true,true_or,Bool.false_eq_true,Bool.false_xor]
  rcases u with a|a|a|a
  · exact ⟨Or.inl (h.2 _ _ a).1,Or.inl (h.2 _ _ a).2⟩
  · exact ⟨Or.inr (h.2 _ _ a).1,Or.inl (h.2 _ _ a).2⟩
  · exact ⟨Or.inl (h.2 _ _ a).1,Or.inr (h.2 _ _ a).2⟩
  · exact ⟨Or.inr (h.2 _ _ a).1,Or.inr (h.2 _ _ a).2⟩

theorem inset_iff {B : Box} {g : Plane} (h : Rect B g) (p r : Int) (d : Nat) :
    Inset B.n B.w B.h d (tiles p r g) ↔
      ∀ s, Ban B p r d s → parity g s.1 s.2 = false := by
  constructor
  · intro i s hs
    obtain ⟨⟨⟨a,b,c⟩,⟨e,f,l⟩⟩,no⟩ := hs
    cases z : parity g s.1 s.2 with
    | false => rfl
    | true =>
      obtain ⟨x,y⟩ := i s.1 s.2 (by simp [tiles,c,l,z])
      rw [fits_edge B B.xgap B.xpos d a b] at x
      rw [fits_edge B B.ygap B.ypos d e f] at y
      exact False.elim (no ⟨x.1,x.2,y⟩)
  · intro no x y eq
    simp [tiles] at eq
    obtain ⟨⟨a,b⟩,hit⟩ := eq
    obtain ⟨u,v⟩ := hit_origin h hit
    have i := signed_hits B x B.xgap u
    have j := signed_hits B y B.ygap v
    have t : Touch B p r (signed B x,signed B y) :=
      ⟨⟨(signed_bounds _ _).1,i,(signed_parity B p x).trans a⟩,
       ⟨(signed_bounds _ _).1,j,(signed_parity B r y).trans b⟩⟩
    have k : Fits B d (signed B x,signed B y) := by
      apply Classical.byContradiction
      intro bad
      have z := no _ ⟨t,bad⟩
      exact Bool.false_ne_true (z.symm.trans ((parity_signed h.1 x y).trans hit))
    have hx := (fits_edge B B.xgap B.xpos d t.1.1 i).mpr ⟨k.1,k.2.1⟩
    have hy := (fits_edge B B.ygap B.ypos d t.2.1 j).mpr k.2.2
    rw [edge_iff B.pos B.xgap (by omega),signed_mod] at hx
    rw [edge_iff B.pos B.ygap (by omega),signed_mod] at hy
    exact ⟨(edge_iff B.pos B.xgap (by omega)).mpr hx,
           (edge_iff B.pos B.ygap (by omega)).mpr hy⟩

theorem dual_blocked (B : Box) (p r : Int) (d e : Nat) (g : Plane) :
    Dual (dot B) (Rect B) (Paint B p r (Blocked B p r d e)) g ↔
      Rect B g ∧ Inset B.n B.w B.h d (tiles p r g) ∧
      Inset B.n B.w B.h e (tiles (p+1) (r+1) g) := by
  rw [dual_paint (block_sub B p r d e)]
  apply and_congr_right
  intro h
  rw [inset_iff h,inset_iff h]
  constructor
  · intro m
    exact ⟨fun s u => m s (Or.inl u),fun s u => m s (Or.inr u)⟩
  · rintro ⟨a,b⟩ s (u|u)
    · exact a s u
    · exact b s u

end OneBit.Rank
