import OneBit.RankProjection

/-! translating the projected span to explicit parity tests and moving the
window of allowed edits backwards in time by any number of layers. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus

def Legal (B : Box) (p r : Int) (g : Plane) :=
  Raster.Legal B.w.toNat B.h.toNat (p%2).toNat (r%2).toNat (fun i j => g i j)

def indices (f : Plane) : Raster.Grid := fun i j => f (i-1) (j-1)

theorem tile_labels {B : Box} (p r : Int) (f : Plane) (i j : Nat)
    (h : inside B (i,j)) :
    Raster.paint (p%2).toNat (r%2).toNat (indices f) i j = draw B p r f i j := by
  rw [draw_at h]
  simp only [Raster.paint,indices,first,atSite,base,anchor,Int.natCast_succ,Int.add_sub_cancel]
  have e : (i+(p%2).toNat)%2 = (j+(r%2).toNat)%2 ↔
      ((i:Int)-p)%2 = ((j:Int)-r)%2 := by omega
  simp only [e]
  by_cases x : ((i:Int)-p)%2=0 <;> by_cases y : ((j:Int)-r)%2=0
  · simp [x,y,show ((i:Int)-(p+1))%2=1 by omega,
      show ((j:Int)-(r+1))%2=1 by omega]
  · simp [x,show ((j:Int)-r)%2=1 by omega,show ((i:Int)-(p+1))%2=1 by omega,
      show ((j:Int)-(r+1))%2=0 by omega]
  · simp [y,show ((i:Int)-p)%2=1 by omega,show ((i:Int)-(p+1))%2=0 by omega,
      show ((j:Int)-(r+1))%2=1 by omega,Bool.xor_comm]
  · simp [show ((i:Int)-p)%2=1 by omega,show ((j:Int)-r)%2=1 by omega,
      show ((i:Int)-(p+1))%2=0 by omega,
      show ((j:Int)-(r+1))%2=0 by omega,Bool.xor_comm]

theorem span_legal (B : Box) (p r : Int) (g : Plane) :
    Span B p r g ↔ Rect B g ∧ Legal B p r g := by
  rw [span_draw,Legal,Raster.tile_span_iff]
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨proj_rect _ _,indices f,?_⟩
    intro x y a b
    exact tile_labels p r f x y (by simp only [inside,between]; omega)
  · rintro ⟨a,l,H⟩
    let f : Plane := fun x y => l (x+1).toNat (y+1).toNat
    have e : indices f = l := by funext i j; simp [indices,f]
    refine ⟨f,?_⟩
    apply rect_ext (proj_rect _ _) a
    intro x y h
    have u := H x.toNat y.toNat (by have := h.1.1; have := h.1.2; omega) (by have := h.2.1; have := h.2.2; omega)
    have xi : (x.toNat:Int)=x := Int.toNat_of_nonneg h.1.1
    have yi : (y.toNat:Int)=y := Int.toNat_of_nonneg h.2.1
    rw [←e,tile_labels (B:=B) p r _ _ _ (by rwa [xi,yi]),xi,yi] at u
    exact u

theorem reachable_iff (B : Box) (p r : Int) (L : Nat)
    (hL : min B.w B.h + 2 ≤ (L:Int)) (f : Plane) :
    Reachable B p r L f ↔ Rect B f ∧ Legal B p r f := by
  rw [full_image _ _ _ _ hL,span_legal]

def delay : Nat → (Nat → Plane) → Nat → Plane
  | 0,d => d
  | k+1,d => fun i => Nat.casesOn i Z (delay k d)

def Delayed (B : Box) (p r : Int) (k L : Nat) (f : Plane) :=
  ∃ d, control B d ∧ proj B (run p r (k+(L+1)) (delay k d) Z) = f

theorem delay_control {B : Box} {d : Nat → Plane} (h : control B d) (k : Nat) :
    control B (delay k d) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rintro (_|i)
    · exact (no_edits B) 0
    · exact ih i

theorem delay_off (k : Nat) : delay k off = off := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [delay,ih]
    funext i
    cases i <;> rfl

theorem delay_add (k : Nat) (d e : Nat → Plane) :
    delay k (fun i => d i ⊞ e i) = fun i => delay k d i ⊞ delay k e i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

theorem delayed_space (B : Box) (p r : Int) (k L : Nat) :
    Space (Delayed B p r k L) := by
  constructor
  · exact ⟨off,no_edits _,by rw [delay_off,run_zero,proj_zero]⟩
  · rintro _ _ ⟨d,h,rfl⟩ ⟨e,j,rfl⟩
    refine ⟨fun i => d i ⊞ e i, ?_,?_⟩
    · intro i
      exact ⟨per_add (h i).1 (j i).1,by rw [proj_add,(h i).2,(j i).2,Wave.zz]⟩
    · have q := run_add p r (k+(L+1)) (delay k d) (delay k e) Z Z
      rw [Wave.zz] at q
      rw [delay_add,q,proj_add]

theorem delayed_sub (B : Box) (p r : Int) (k L : Nat) :
    ∀ f, Delayed B p r k L f → Rect B f := by
  rintro _ ⟨_,_,rfl⟩
  exact proj_rect _ _

def Silence (B : Box) (p r : Int) (k L : Nat) (f : Plane) :=
  ∀ d, control B d → dot B f (run p r (k+(L+1)) (delay k d) Z) = false

theorem silence_iff {B : Box} (p r : Int) (k L : Nat)
    {f : Plane} (h : Periodic B.n f) :
    Silence B p r k L f ↔
    Hidden B.n B.w B.h L (fun i => trajectory p r f (k+1+i)) := by
  induction k generalizing p r f with
  | zero =>
    rw [show Silence B p r 0 L f = Quiet B p r (L+1) f by simp [Silence,Quiet,delay],
      quiet_iff _ _ _ h]
    constructor
    · intro u i hi
      exact u _ (by omega) (by omega)
    · intro u i hi t
      have e := u (i-1) (by omega)
      change Supported B.n B.w B.h (trajectory p r f (0+1+(i-1))) at e
      rwa [show 0+1+(i-1) = i by omega] at e
  | succ k ih =>
    have step (d : Nat → Plane) (hd : control B d) :
        dot B f (run p r (k+1+(L+1)) (delay (k+1) d) Z) =
        dot B (layer p r f) (run (p+1) (r+1) (k+(L+1)) (delay k d) Z) := by
      rw [show k+1+(L+1)=k+(L+1)+1 by omega,run]
      change dot B f (layer p r (run (p+1) (r+1) (k+(L+1)) (delay k d) Z ⊞ Z)) = _
      rw [Wave.rz,adjoint h (run_per (delay_control hd _) _ _ _ (per_zero _))]
    have e : Silence B p r (k+1) L f ↔ Silence B (p+1) (r+1) k L (layer p r f) := by
      constructor
      · intro a d hd; rw [←step d hd]; exact a d hd
      · intro a d hd; rw [step d hd]; exact a d hd
    rw [e,ih _ _ (periodic_layer B.even h _ _)]
    have aux (i : Nat) :
        trajectory p r f (k+1+1+i) = trajectory (p+1) (r+1) (layer p r f) (k+1+i) := by
      rw [show k+1+1+i=k+1+i+1 by omega,trajectory_tail]
    simp only [aux]

theorem delayed_full (B : Box) (p r : Int) (k L : Nat)
    (hL : min B.w B.h + 2 ≤ (L:Int)) : Delayed B p r k L = Span B p r := by
  apply same_image (delayed_space ..) (paint_space ..) (delayed_sub _ _ _ _ _) (paint_sub _ _ _ _)
  intro f
  change _ ↔ perp B (Span B p r) f
  rw [span_dual]
  unfold perp Dual
  apply and_congr_right
  intro a
  have len : 2 ≤ L := by have := B.xpos; have := B.ypos; omega
  have s := (silence_iff (B:=B) p r k L a.1).trans
    (shifted_iff B.pos B.xgap B.ygap len hL (evolves_trajectory p r f) (k+1))
  constructor
  · intro v
    exact (s.mp (by
      intro d hd
      rw [←dot_restrict a]
      exact v _ ⟨d,hd,rfl⟩)).2
  · intro v
    rintro _ ⟨d,hd,rfl⟩
    rw [dot_restrict a]
    exact s.mpr ⟨a.2,v⟩ d hd

/-- any consecutive L+1 ages beginning at age k+1. -/
theorem delayed_count (B : Box) (p r : Int) (k L : Nat)
    (hL : min B.w B.h + 2 ≤ (L:Int)) :
    Has (Delayed B p r k L) (2^D B p r) := by
  rw [delayed_full _ _ _ _ _ hL]
  exact D_count ..

end OneBit.Rank
