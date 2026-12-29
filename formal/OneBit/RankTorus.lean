import OneBit.RankSpace

/-! the dot product on a periodic board and its restriction to a rectangle. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

structure Box where
  n : Int
  w : Int
  h : Int
  even : n%2 = 0
  xgap : w+2 ≤ n
  ygap : h+2 ≤ n
  xpos : 1 ≤ w
  ypos : 1 ≤ h

theorem Box.pos (B : Box) : 0 < B.n := by have := B.xgap; have := B.xpos; omega

def between (w x : Int) := 0 ≤ x ∧ x < w

def axis (w : Int) := (List.range w.toNat).map (fun i : Nat => (i:Int))

theorem axis_list (w : Int) : Lists (between w) (axis w) := by
  constructor
  · exact map_distinct _ List.nodup_range (by intro a _ b _ e; omega)
  · intro a
    simp only [axis,List.mem_map,List.mem_range,between]
    constructor
    · rintro ⟨x,h,rfl⟩; omega
    · intro h; exact ⟨a.toNat, by omega, by omega⟩

def inside (B : Box) (s : Site) := between B.w s.1 ∧ between B.h s.2
def cells (B : Box) := cross (axis B.w) (axis B.h)
def sites (B : Box) := cross (axis B.n) (axis B.n)
def InBoard (B : Box) (s : Site) := between B.n s.1 ∧ between B.n s.2

theorem cells_list (B : Box) : Lists (inside B) (cells B) := by
  refine ⟨cross_distinct (axis_list _).distinct (axis_list _).distinct,?_⟩
  rintro ⟨x,y⟩
  rw [cells,cross_mem,(axis_list _).mem,(axis_list _).mem]
  rfl

theorem sites_list (B : Box) : Lists (InBoard B) (sites B) := by
  refine ⟨cross_distinct (axis_list _).distinct (axis_list _).distinct,?_⟩
  rintro ⟨x,y⟩
  rw [sites,cross_mem,(axis_list _).mem,(axis_list _).mem]
  rfl

theorem inside_board {B : Box} {s : Site} (h : inside B s) : InBoard B s := by
  have := B.xgap
  have := B.ygap
  unfold inside between at h
  unfold InBoard between
  omega

def lift (B : Box) (f : Plane) : Plane := fun x y => f (x%B.n) (y%B.n)
def delta (B : Box) (s : Site) : Plane := lift B (unit s)

theorem lift_per (B : Box) (f : Plane) : Periodic B.n (lift B f) := by
  intro x y
  simp [lift]

theorem lift_eq {B : Box} {s : Site} (h : InBoard B s) (f : Plane) :
    atSite (lift B f) s = atSite f s := by
  simp only [lift,atSite]
  rw [Int.emod_eq_of_lt h.1.1 h.1.2, Int.emod_eq_of_lt h.2.1 h.2.2]

theorem inMod (B : Box) (x : Int) : between B.n (x%B.n) :=
  ⟨Int.emod_nonneg _ (by have := B.pos; omega),Int.emod_lt_of_pos _ B.pos⟩

theorem cyc_mod {n : Int} {f : Int → Bool} (p : ∀ x, f (x+n) = f x) (x : Int) :
    f (x%n) = f x := by
  have pos (y : Int) (m : Nat) : f (y+n*m) = f y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,←Int.add_assoc,p,ih]
  have all (y k : Int) : f (y+n*k) = f y := by
    cases k with
    | ofNat m => exact pos _ _
    | negSucc m =>
      rw [Int.negSucc_eq,Int.mul_neg]
      have e := pos (y+ -(n*(↑m+1))) (m+1)
      rw [Int.natCast_succ] at e
      have E : y + -(n*(↑m+1)) + n*(↑m+1) = y := by omega
      rw [E] at e
      exact e.symm
  have e := all (x%n) (x/n)
  rw [Int.emod_add_mul_ediv] at e
  exact e.symm

theorem per_mod {n : Int} {f : Plane} (p : Periodic n f) (x y : Int) :
    f (x%n) (y%n) = f x y := by
  rw [cyc_mod (f:=fun a => f a (y%n)) (fun a => (p a _).1) x]
  exact cyc_mod (f:=f x) (fun b => (p x b).2) y

theorem per_ext {B : Box} {f g : Plane} (u : Periodic B.n f) (v : Periodic B.n g)
    (h : ∀ x y, InBoard B (x,y) → f x y = g x y) : f = g := by
  funext x y
  rw [←per_mod u x y, ←per_mod v x y]
  exact h _ _ ⟨inMod _ _,inMod _ _⟩

theorem per_zero (n : Int) : Periodic n Z := by intro x y; exact ⟨rfl,rfl⟩
theorem per_add {n : Int} {f g : Plane} (u : Periodic n f) (v : Periodic n g) :
    Periodic n (f ⊞ g) := by
  intro x y
  simp [plus,(u x y).1,(u x y).2,(v x y).1,(v x y).2]

theorem cell_iff {n w x : Int} (hn : 0 < n) (hw : w + 2 ≤ n) :
    Cell n w x ↔ x%n < w := by
  constructor
  · rintro ⟨k,h⟩
    have e := Int.add_mul_emod_self_right (x-k*n) k n
    rw [Int.sub_add_cancel,Int.emod_eq_of_lt (by omega : 0 ≤ x-k*n) (by omega : x-k*n < n)] at e
    omega
  · intro h
    refine ⟨x/n,?_⟩
    have E := Int.emod_add_mul_ediv x n
    rw [Int.mul_comm n] at E
    have := Int.emod_nonneg x (by omega : n ≠ 0)
    omega

theorem edge_iff {n w x s : Int} (_hn : 0 < n) (hw : w+2 ≤ n) (hs : 0 ≤ s) :
    Edge n w s x ↔ s ≤ x%n ∧ x%n+2+s ≤ w := by
  constructor
  · rintro ⟨k,h⟩
    have e := Int.add_mul_emod_self_right (x-k*n) k n
    rw [Int.sub_add_cancel] at e
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ x-k*n) (by omega : x-k*n < n)] at e
    omega
  · intro h
    refine ⟨x/n,?_⟩
    have E := Int.emod_add_mul_ediv x n
    rw [Int.mul_comm n] at E
    omega

def Rect (B : Box) (f : Plane) := Periodic B.n f ∧ Supported B.n B.w B.h f

def restrict (B : Box) (f : Plane) : Plane :=
  fun x y => if 0 ≤ x ∧ x < B.w ∧ 0 ≤ y ∧ y < B.h then f x y else false

def proj (B : Box) (f : Plane) : Plane := lift B (restrict B f)

theorem restr_iff (B : Box) (f : Plane) :
    On (inside B) f ↔ restrict B f = f := by
  constructor
  · intro h; funext x y
    cases e : f x y
    · simp [restrict,e]
    · obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h _ _ e
      simp [restrict,e,a,b,c,d]
  · intro h x y u
    rw [←h] at u
    simp [restrict] at u
    exact ⟨⟨u.1.1,u.1.2.1⟩,u.1.2.2⟩

theorem proj_at {B : Box} {x y : Int} (h : inside B (x,y)) (f : Plane) :
    proj B f x y = f x y := by
  change atSite _ (x,y) = _
  rw [lift_eq (inside_board h)]
  simp [atSite,restrict,h.1.1,h.1.2,h.2.1,h.2.2]

theorem proj_rect (B : Box) (f : Plane) : Rect B (proj B f) := by
  refine ⟨lift_per _ _,?_⟩
  intro x y e
  simp [proj,lift,restrict] at e
  exact ⟨(cell_iff B.pos B.xgap).mpr e.1.2.1,(cell_iff B.pos B.ygap).mpr e.1.2.2.2⟩

theorem rect_ext {B : Box} {f g : Plane} (a : Rect B f) (b : Rect B g)
    (h : ∀ x y, inside B (x,y) → f x y = g x y) : f = g := by
  refine per_ext (B:=B) a.1 b.1 ?_
  intro x y H
  by_cases t : inside B (x,y)
  · exact h x y t
  have e (v : Plane) (u : Rect B v) : v x y = false := by
    cases z : v x y with
    | false => rfl
    | true =>
      obtain ⟨i,j⟩ := u.2 _ _ z
      rw [cell_iff B.pos B.xgap,Int.emod_eq_of_lt H.1.1 H.1.2] at i
      rw [cell_iff B.pos B.ygap,Int.emod_eq_of_lt H.2.1 H.2.2] at j
      exact False.elim (t ⟨⟨H.1.1,i⟩,⟨H.2.1,j⟩⟩)
  rw [e f a,e g b]

theorem proj_fixed {B : Box} {f : Plane} (a : Rect B f) : proj B f = f :=
  rect_ext (proj_rect _ _) a (fun _ _ h => proj_at h f)

theorem rect_space (B : Box) : Space (Rect B) := by
  refine ⟨⟨per_zero _,by intro x y h; contradiction⟩,?_⟩
  intro a b h k
  refine ⟨per_add h.1 k.1,?_⟩
  intro x y t
  cases e : a x y
  · exact k.2 x y (by simpa [plus,e] using t)
  · exact h.2 x y e

theorem rect_count (B : Box) : Has (Rect B) (2^(cells B).length) := by
  apply (words (cells_list B)).map (proj B)
  · intro a ha b hb e
    funext x y
    by_cases H : inside B (x,y)
    · rw [←proj_at H a,e,proj_at H]
    · have D {f : Plane} (v : On (inside B) f) : f x y = false := by
        cases z : f x y with
        | false => rfl
        | true => exact False.elim (H (v _ _ z))
      rw [D ha,D hb]
  · intro b
    constructor
    · intro h
      refine ⟨restrict B b, ?_,?_⟩
      · intro x y u
        simp [restrict] at u
        exact ⟨⟨u.1.1,u.1.2.1⟩,u.1.2.2⟩
      · exact rect_ext (proj_rect _ _) h (by
          intro x y u
          rw [proj_at u]
          simp [restrict,u.1.1,u.1.2,u.2.1,u.2.2])
    · rintro ⟨a,_,rfl⟩; exact proj_rect _ _
