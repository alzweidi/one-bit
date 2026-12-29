import OneBit.RankIncidence

/-! theorem 2. a duplicate-free list of actual edit outcomes has length
2^dimension. the proof transfers the count through the dual middle field. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus

def timeCount (B : Box) (p r : Int) (L i : Nat) :=
  c B (p+i) (r+i) (depth L i)

def dimension (B : Box) (p r : Int) (L : Nat) : Nat :=
  if L=0 then 0
  else if L=1 then b B p r - c B p r 0
  else
    let j := middle L
    D B p r - (timeCount B p r L j + timeCount B p r L (j+1) - 1)

theorem D_shift (B : Box) (p r : Int) (i : Nat) :
    D B (p+i) (r+i) = D B p r := by
  have e (w x y : Int) (h : x%2 = y%2) : runs w x = runs w y := by
    unfold runs; rw [h]
  unfold D b
  by_cases k : i%2=0
  · rw [e B.w (p+i) p (by omega),e B.h (r+i) r (by omega),
       e B.w (p+i+1) (p+1) (by omega),e B.h (r+i+1) (r+1) (by omega)]
  · rw [e B.w (p+i) (p+1) (by omega),e B.h (r+i) (r+1) (by omega),
       e B.w (p+i+1) p (by omega),e B.h (r+i+1) r (by omega),Nat.add_comm]

theorem trajectory_injective (p r : Int) (i : Nat) (f g : Plane)
    (h : trajectory p r f i = trajectory p r g i) : f = g := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [trajectory,trajectory] at h
    exact ih (by rw [←layer_inverse (p+i) (r+i) (trajectory p r f i),h,layer_inverse])

def Mid (B : Box) (p r : Int) (L : Nat) :=
  let j := middle L
  Paint B (p+j) (r+j) (Blocked B (p+j) (r+j) (depth L j) (depth L (j+1)))

theorem mid_dual (B : Box) (p r : Int) (L : Nat) (f : Plane) :
    Dual (dot B) (Rect B) (Mid B p r L) f ↔
      Periodic B.n f ∧ MiddleCondition B.n B.w B.h p r L f := by
  simp only [Mid,dual_blocked,Rect,MiddleCondition,Int.natCast_succ,←Int.add_assoc,and_assoc]

theorem transport (B : Box) (p r : Int) (L : Nat) (hL : 2 ≤ L) (f : Plane) :
    Dual (dot B) (Rect B) (Mid B p r L) f ↔
      ∃ g, Dual (dot B) (Rect B) (Reachable B p r L) g ∧
        trajectory p r g (middle L + 1) = f := by
  rw [mid_dual]
  constructor
  · rintro ⟨hf,h⟩
    obtain ⟨g,hg,rfl⟩ := prescribe B.even p r (middle L+1) f hf
    refine ⟨g,(dual_reach _ _ _ _ _).mpr ⟨hg,?_⟩,rfl⟩
    exact (middle_iff B.pos B.xgap B.ygap hL (evolves_trajectory p r g)).mpr h
  · rintro ⟨g,h,rfl⟩
    obtain ⟨hg,k⟩ := (dual_reach _ _ _ _ _).mp h
    exact ⟨periodic_trajectory B.even hg p r _,
      (middle_iff B.pos B.xgap B.ygap hL (evolves_trajectory p r g)).mp k⟩

theorem rank_ge_two (B : Box) (p r : Int) (L : Nat) (hL : 2 ≤ L) :
    Has (Reachable B p r L) (2^dimension B p r L) := by
  apply transfer (arena B) (reach_space B p r L) (Q:=Mid B p r L) (paint_space ..)
    (reach_sub _ _ _ _) (paint_sub _ _ _ _) (fun g => trajectory p r g (middle L+1))
    (fun _ _ _ _ h => trajectory_injective _ _ _ _ _ h) (transport B p r L hL)
  have card := exact_count B (p+middle L) (r+middle L)
    (depth L (middle L)) (depth L (middle L + 1))
  rw [D_shift] at card
  simpa only [Mid,dimension,show L ≠ 0 by omega,show L ≠ 1 by omega,ite_false,
    timeCount,Int.natCast_succ,←Int.add_assoc] using card

theorem first_dual (B : Box) (p r : Int) (f : Plane) :
    Dual (dot B) (Rect B) (Reachable B p r 1) f ↔
    Dual (dot B) (Rect B) (Paint B p r (Ban B p r 0)) f := by
  rw [dual_reach,oneStep_iff B.pos B.xgap B.ygap (evolves_trajectory p r f),
    dual_paint (ban_sub B p r 0)]
  simp only [sums,trajectory,Int.natCast_zero,Int.add_zero,←and_assoc,Rect]
  apply and_congr_right
  intro h
  exact inset_iff (B:=B) h _ _ _

theorem rank_one (B : Box) (p r : Int) :
    Has (Reachable B p r 1) (2^dimension B p r 1) := by
  apply transfer (arena B) (reach_space B p r 1) (paint_space B p r (Ban B p r 0))
    (reach_sub _ _ _ _) (paint_sub _ _ _ _) id (fun _ _ _ _ e => e) _ (one_count ..)
  intro f
  simp [first_dual]

/-- exact number of distinct changes for every nonempty rectangle, either
alignment, either final phase and every deadline on an even torus. -/
theorem finite_rank (B : Box) (p r : Int) (L : Nat) :
    Has (Reachable B p r L) (2^dimension B p r L) := by
  match L with
  | 0 =>
    refine ⟨[Z],⟨by simp,?_⟩,rfl⟩
    intro f
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact (reach_space B p r 0).zero
    · rintro ⟨_,_,rfl⟩
      exact proj_zero _
  | 1 => exact rank_one ..
  | i+2 => exact rank_ge_two _ _ _ _ (by omega)

end OneBit.Rank
