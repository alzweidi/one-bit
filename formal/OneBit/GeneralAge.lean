import OneBit.General

/-! translating a complete period of ages to all strictly positive ages. -/
namespace OneBit.General
open Geometry Wave

theorem odd_period (b t : Nat) : odd ↑(2^(b+1)+t : Nat) = odd t := by
  unfold odd
  rw [Nat.pow_succ]
  congr 1
  omega

theorem advance (b t : Nat) (p : Bool) (v : Grid) (hv : Periodic (2^(b+1)) v) :
    board p v (2^(b+1)+t) = board p v t := by
  induction t with
  | zero => exact period p b v hv
  | succ t ih =>
    rw [← Nat.add_assoc, board, board, ih, phaseParity, phaseParity, odd_period]

theorem impulse_periodic (N x y : Int) : Periodic N (move x y (delta N)) := by
  have a (v s : Int) : v+N-s = v-s+N := by omega
  constructor <;> intro i j <;> simp [move,delta,a]

theorem difference_cycle (b : Nat) (q : Int) (p : Point) (u : Grid)
    (e : 4*q = (2:Int)^(b+1)) :
    Readout.difference (4*q) p.x p.y (2^(b+1)+p.t) u =
      Readout.difference (4*q) p.x p.y p.t u := by
  simp only [Readout.difference_eq,e,odd_period,advance _ _ _ _ (impulse_periodic _ _ _)]

theorem age_cycle (b : Nat) (q w h : Int) (p : Point) (u : Grid)
    (e : 4*q = (2:Int)^(b+1)) :
    read q w h {p with t := 2^(b+1)+p.t} u = read q w h p u := by
  funext a c
  exact congrFun (congrFun (difference_cycle b q p u e) a.val) c.val

/-- signed representatives of the reflected source, with unrestricted positive age. -/
def positive (q w h : Int) (region : Point → Prop) (u : Grid) (m : Mask w h) : Prop :=
  ∃ p, -2*q ≤ p.x ∧ p.x < 2*q ∧ -2*q ≤ p.y ∧ p.y < 2*q ∧
    0 < p.t ∧ region p ∧ read q w h p u = m

theorem observed_iff {α : Type} (f : Grid → α) (b : Nat) (q : Int) (region : Point → Prop)
    (static : ∀ (p : Point) (t : Nat), region {p with t := t} ↔ region p)
    (u : Grid) (m : α) (e : 4*q = (2:Int)^(b+1)) :
    (∃ p, -2*q ≤ p.x ∧ p.x < 2*q ∧ -2*q ≤ p.y ∧ p.y < 2*q ∧
      0 < p.t ∧ region p ∧ f (Readout.difference (4*q) p.x p.y p.t u) = m) ↔
    (∃ p, valid q p ∧ region p ∧ f (Readout.difference (4*q) p.x p.y p.t u) = m) := by
  have hs : 4*q = ↑((2:Nat)^(b+1)) := by simpa using e
  constructor
  · rintro ⟨⟨x,y,t⟩,xl,xh,yl,yh,ht,r,rfl⟩
    clear ht
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases a : t < 2^(b+1)
      · exact ⟨⟨x,y,t⟩, ⟨xl,xh,yl,yh,by dsimp; omega⟩,r,rfl⟩
      · let j := t-2^(b+1)
        have pos := Nat.two_pow_pos (b+1)
        have jt : j < t := by unfold j; omega
        have et : 2^(b+1)+j = t := by unfold j; omega
        have hr : region ⟨x,y,j⟩ := (static ⟨x,y,t⟩ j).mpr r
        have step := difference_cycle b q ⟨x,y,j⟩ u e
        simp only [et] at step
        rw [step]
        exact ih j jt xl xh yl yh hr
  · rintro ⟨p,⟨xl,xh,yl,yh,_⟩,r,rfl⟩
    exact ⟨{p with t := 2^(b+1)+p.t},xl,xh,yl,yh,by
      dsimp; have := Nat.two_pow_pos (b+1); omega,
      (static p _).mpr r,congrArg f (difference_cycle b q p u e)⟩

theorem positive_iff (b : Nat) (q w h : Int) (region : Point → Prop)
    (static : ∀ (p : Point) (t : Nat), region {p with t := t} ↔ region p)
    (u : Grid) (m : Mask w h) (e : 4*q = (2:Int)^(b+1)) :
    positive q w h region u m ↔ attained q w h region u m :=
  observed_iff (fun g (a : {x // inside w x}) (c : {y // inside h y}) => g a.val c.val)
    b q region static u m e

end OneBit.General
