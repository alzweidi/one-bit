import OneBit.RankEdit

/-! a tile is indexed by its unique touching origin in the signed
window [-1,w) × [-1,h). pinning one label removes the single dependency. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def touches (w p x : Int) := -1 ≤ x ∧ x < w ∧ (x-p)%2=0

def Touch (B : Box) (p r : Int) (s : Site) :=
  touches B.w p s.1 ∧ touches B.h r s.2

def AllTiles (B : Box) (p r : Int) (s : Site) :=
  Touch B p r s ∨ Touch B (p+1) (r+1) s

def base (p r x y : Int) : Site := (anchor p x,anchor r y)

def first (p r : Int) (f : Plane) : Plane :=
  fun x y => atSite f (base p r x y)

def draw (B : Box) (p r : Int) (f : Plane) :=
  proj B (first p r f ⊞ first (p+1) (r+1) f)

def Paint (B : Box) (p r : Int) (S : Site → Prop) (g : Plane) : Prop :=
  ∃ f, On S f ∧ draw B p r f = g

theorem draw_add (B : Box) (p r : Int) (f g : Plane) :
    draw B p r (f ⊞ g) = draw B p r f ⊞ draw B p r g := by
  unfold draw
  rw [←proj_add]
  congr 1
  funext x y
  simp only [first,atSite,plus]
  ac_rfl

theorem draw_zero (B : Box) (p r : Int) : draw B p r Z = Z := proj_zero B

theorem paint_space (B : Box) (p r : Int) (S : Site → Prop) : Space (Paint B p r S) := by
  constructor
  · exact ⟨Z,by intro x y h; contradiction,draw_zero ..⟩
  · rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨_,on_add h k,draw_add ..⟩

theorem paint_sub (B : Box) (p r : Int) (S : Site → Prop) :
    ∀ f, Paint B p r S f → Rect B f := by
  rintro _ ⟨_,_,rfl⟩
  exact proj_rect _ _

theorem touch_at {B : Box} (p r : Int) {x y : Int} (h : inside B (x,y)) :
    Touch B p r (base p r x y) := by
  simp only [inside,between] at h
  simp only [Touch,touches,base,anchor]
  omega

theorem no_both {B : Box} {p r : Int} {s : Site}
    (h : Touch B p r s) (k : Touch B (p+1) (r+1) s) : False := by
  unfold Touch touches at h k
  omega

theorem origin_for {B : Box} {p r : Int} {s : Site} (h : Touch B p r s) :
    ∃ x y, inside B (x,y) ∧ base p r x y = s := by
  rcases s with ⟨x,y⟩
  have := B.xpos
  have := B.ypos
  refine ⟨max x 0,max y 0,?_⟩
  simp only [Touch,touches] at h
  simp only [inside,between,base,Prod.mk.injEq,anchor]
  omega

theorem centre_inside (B : Box) : inside B (0,0) :=
  ⟨⟨by decide,B.xpos⟩,⟨by decide,B.ypos⟩⟩

theorem active (B : Box) (p r : Int) : AllTiles B p r (base p r 0 0) :=
  Or.inl (touch_at _ _ (centre_inside B))

theorem draw_at {B : Box} {x y : Int} (h : inside B (x,y)) (p r : Int) (f : Plane) :
    draw B p r f x y = (first p r f x y ^^ first (p+1) (r+1) f x y) :=
  proj_at h _

private theorem step_share (p x : Int) : anchor p x = anchor p (x+1) ∨
    anchor (p+1) x = anchor (p+1) (x+1) := by unfold anchor; omega

theorem connected {B : Box} {p r : Int} {f : Plane} (e : draw B p r f = Z) :
    ∀ s, AllTiles B p r s → atSite f s = first p r f 0 0 := by
  have agree (x y : Int) (h : inside B (x,y)) :
      first p r f x y = first (p+1) (r+1) f x y := by
    apply (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide)
    rw [←draw_at h,e]
    rfl
  have constant (x y : Nat) (h : inside B (x,y)) :
      first p r f x y = first p r f 0 0 := by
    induction x with
    | zero =>
      induction y with
      | zero => rfl
      | succ y ih =>
        have pred : inside B (↑(0:Nat),y) := by
          simp only [inside,between] at *; omega
        rw [←ih pred]
        rcases step_share r y with a|a
        · simp only [first,base,Int.natCast_succ,a]
        · rw [agree _ _ h,agree _ _ pred]
          simp only [first,base,Int.natCast_succ,a]
    | succ x ih =>
      have pred : inside B (x,y) := by
        simp only [inside,between] at *; omega
      rw [←ih pred]
      rcases step_share p x with a|a
      · simp only [first,base,Int.natCast_succ,a]
      · rw [agree _ _ h,agree _ _ pred]
        simp only [first,base,Int.natCast_succ,a]
  have all (x y : Int) (h : inside B (x,y)) :
      first p r f x y = first p r f 0 0 := by
    have a : (x.toNat:Int) = x := Int.toNat_of_nonneg h.1.1
    have b : (y.toNat:Int) = y := Int.toNat_of_nonneg h.2.1
    simpa only [a,b] using constant x.toNat y.toNat (by rwa [a,b])
  rintro s (u|u)
  · obtain ⟨x,y,h,rfl⟩ := origin_for u
    exact all x y h
  · obtain ⟨x,y,h,rfl⟩ := origin_for u
    exact (agree x y h).symm.trans (all x y h)

theorem independent {B : Box} {p r : Int} {S : Site → Prop} {s : Site}
    (sub : ∀ a, S a → AllTiles B p r a) (hs : AllTiles B p r s) (miss : ¬S s) :
    ∀ f, On S f → ∀ g, On S g → draw B p r f = draw B p r g → f = g := by
  intro f hf g hg e
  have z : draw B p r (f ⊞ g) = Z := by rw [draw_add,e,Wave.zz]
  have none : first p r (f ⊞ g) 0 0 = false := by
    rw [←connected z s hs]
    cases H : atSite (f ⊞ g) s with
    | false => rfl
    | true => exact False.elim (miss (on_add hf hg _ _ H))
  funext x y
  apply (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide)
  change (f ⊞ g) x y = false
  cases H : (f ⊞ g) x y with
  | false => rfl
  | true =>
    have u := connected z (x,y) (sub _ (on_add hf hg _ _ H))
    exact u.symm.trans H |>.symm.trans none

theorem paint_count {B : Box} {p r : Int} {S : Site → Prop} {s : Site} {l : List Site}
    (h : Lists S l) (sub : ∀ a, S a → AllTiles B p r a)
    (hs : AllTiles B p r s) (miss : ¬S s) :
    Has (Paint B p r S) (2^l.length) :=
  (words h).map (draw B p r) (independent sub hs miss) (fun _ => Iff.rfl)

theorem all_count {B : Box} {p r : Int} {l : List Site} (h : Lists (AllTiles B p r) l) :
    Has (Paint B p r (AllTiles B p r)) (2^(l.length - 1)) := by
  classical
  let s := base p r 0 0
  let S := fun u => AllTiles B p r u ∧ u ≠ s
  have H : Lists S (l.erase s) := by
    refine ⟨h.distinct.erase _,?_⟩
    intro a
    by_cases e : a = s
    · subst a; simp [S,h.distinct.not_mem_erase]
    · simp only [S,List.mem_erase_of_ne e,h.mem]
      exact ⟨fun v => ⟨v,e⟩,And.left⟩
  have inf := active B p r
  have card := paint_count H (fun _ u => u.1) inf (by simp [S,s])
  rw [List.length_erase_of_mem ((h.mem _).mpr inf)] at card
  suffices e : Paint B p r (AllTiles B p r) = Paint B p r S by rw [e]; exact card
  funext g
  apply propext
  constructor
  · rintro ⟨f,hf,rfl⟩
    let c := atSite f s
    let u : Plane := fun x y => if AllTiles B p r (x,y) then c else false
    have hu : On (AllTiles B p r) u := by
      intro x y v
      simp [u] at v
      exact v.1
    refine ⟨f ⊞ u,?_,?_⟩
    · intro x y e
      have H := on_add hf hu _ _ e
      refine ⟨H,?_⟩
      intro a
      have eq : c = f x y := by change atSite f s = _; rw [←a]; rfl
      simp [plus,u,H,eq] at e
    · rw [draw_add]
      suffices z : draw B p r u = Z by rw [z,Wave.rz]
      apply rect_ext (proj_rect _ _) (rect_space _).zero
      intro x y h
      have ax : AllTiles B p r (base p r x y) := Or.inl (touch_at _ _ h)
      have ay : AllTiles B p r (base (p+1) (r+1) x y) := Or.inr (touch_at _ _ h)
      rw [proj_at h]
      change ((if AllTiles B p r (base p r x y) then c else false) ^^
        (if AllTiles B p r (base (p+1) (r+1) x y) then c else false)) = false
      simp [ax,ay]
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,fun x y h => (hf _ _ h).1,rfl⟩
