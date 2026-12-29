import OneBit.Paths
import OneBit.Refine

/-! signed spatial coordinates stand for the reflected source -s-1.
the quarter side q starts at one. time is unsigned. -/
namespace OneBit.Geometry
open Closure

structure Point where
  x : Int
  y : Int
  t : Nat

def child (p : Point) (d : Nat) : Point :=
  ⟨2*p.x + ↑(d%2), 2*p.y + ↑(d/2%2), 2*p.t + d/4⟩

def valid (q : Int) (p : Point) : Prop :=
  -2*q ≤ p.x ∧ p.x < 2*q ∧ -2*q ≤ p.y ∧ p.y < 2*q ∧ (p.t:Int) < 4*q

def outside (q : Int) (p : Point) : Prop :=
  p.x < -q ∨ q ≤ p.x ∨ p.y < -q ∨ q ≤ p.y

def label (q : Int) (p : Point) (z : Nat) : Prop :=
  (z = 0 ∧ outside q p) ∨ (z = 1 ∧ outside 1 p) ∨
  (¬outside 1 p ∧ (z:Int) = 2-p.x-2*p.y)

def nextTag (z d : Nat) : Nat :=
  if z ≤ 1 ∨ z = 2 + d % 4 then z else 1

theorem grow {q : Int} {p : Point} (h : valid q p) {d : Nat} (hd : d < 8) :
    valid (2*q) (child p d) := by
  simp only [valid, child] at *
  omega

theorem shrink {q : Int} {p : Point} (h : valid (2*q) p) :
    ∃ a d, valid q a ∧ d < 8 ∧ p = child a d := by
  rcases p with ⟨x,y,t⟩
  refine ⟨⟨x/2,y/2,t/2⟩, (x%2).toNat+2*(y%2).toNat+4*(t%2), ?_, ?_, ?_⟩
  · simp only [valid] at *
    omega
  · omega
  · simp only [child, Point.mk.injEq]
    omega

theorem next_iff (q : Int) (p : Point) (d z : Nat) :
    label (2*q) (child p d) z ↔ ∃ b, label q p b ∧ z = nextTag b d := by
  have far : outside (2*q) (child p d) ↔ outside q p := by
    simp only [outside,child]
    omega
  have stay (h : ¬outside 1 p) (b : Nat) (hb : (b:Int) = 2-p.x-2*p.y) :
      2 ≤ b ∧ b < 6 ∧ (¬outside 1 (child p d) ↔ b = 2+d%4) ∧
      (¬outside 1 (child p d) → (b:Int) = 2-(child p d).x-2*(child p d).y) := by
    simp only [outside,child] at *
    omega
  have leave (h : outside 1 p) : outside 1 (child p d) := by
    simp only [outside, child] at *
    omega
  constructor
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨h,hz⟩)
    · exact ⟨0, Or.inl ⟨rfl,far.mp h⟩,rfl⟩
    · by_cases ho : outside 1 p
      · exact ⟨1,Or.inr (Or.inl ⟨rfl,ho⟩),rfl⟩
      · let b := (2-p.x-2*p.y).toNat
        have hb : (b:Int) = 2-p.x-2*p.y := by unfold b; unfold outside at ho; omega
        obtain ⟨a,_,e,_⟩ := stay ho b hb
        exact ⟨b, Or.inr (Or.inr ⟨ho,hb⟩), by unfold nextTag; split; exact False.elim ((e.mpr (by omega)) h); rfl⟩
    · have ho : ¬outside 1 p := fun H => h (leave H)
      have hz' : (z:Int) = 2-p.x-2*p.y := by
        simp only [outside, child] at h hz ho
        omega
      exact ⟨z,Or.inr (Or.inr ⟨ho,hz'⟩), by simp [nextTag, (stay ho z hz').2.2.1.mp h]⟩
  · rintro ⟨b,(⟨rfl,h⟩|⟨rfl,h⟩|⟨h,hb⟩),rfl⟩
    · exact Or.inl ⟨rfl,far.mpr h⟩
    · exact Or.inr (Or.inl ⟨rfl,leave h⟩)
    · obtain ⟨a,_,e,f⟩ := stay h b hb
      unfold nextTag
      split
      · have hn : ¬outside 1 (child p d) := e.mpr (by omega)
        exact Or.inr (Or.inr ⟨hn,f hn⟩)
      · exact Or.inr (Or.inl ⟨rfl, Classical.byContradiction fun hn => by have := e.mp hn; omega⟩)

def first (a : Nat) : Point := ⟨-↑(a%2), -↑(a/2%2), a/4⟩

theorem initial_valid {a b : Nat} (ha : a < 8) (hb : b < 8) :
    valid 1 (child (first a) b) := by
  simp only [valid,child,first]
  omega

theorem initial_all {p : Point} (h : valid 1 p) :
    ∃ a < 8, ∃ b < 8, p = child (first a) b := by
  rcases p with ⟨x,y,t⟩
  simp only [valid] at h
  refine ⟨(-(x/2)).toNat+2*(-(y/2)).toNat+4*(t/2), by omega,
    (x%2).toNat+2*(y%2).toNat+4*(t%2), by omega, ?_⟩
  simp only [child,first,Point.mk.injEq]
  omega

def Holds (q : Int) (p : Point) (z : Nat) : Prop :=
  Refine.Window (z/8) (4*q) p.x p.y p.t

theorem initial_label (a b z : Nat) :
    label 1 (child (first a) b) z ↔
      if a%4 = b%4 then z = 2+a%4 else z = 0 ∨ z = 1 := by
  simp only [label,outside,child,first]
  have ai : a%4 = a%2 + 2*(a/2%2) := by omega
  have bi : b%4 = b%2 + 2*(b/2%2) := by omega
  by_cases x : a%2 = 0 <;> by_cases y : a/2%2 = 0 <;> split <;> omega

theorem mem_base (z : Nat) :
    z ∈ base ↔ ∃ a < 8, ∃ b < 8, label 1 (child (first a) b) (z%8) ∧
      z / 8 = expand (expand start a 2) b 2 := by
  simp only [base, mem_unique, List.mem_flatMap, digits, List.mem_range, initial_label, beq_iff_eq]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

theorem seed (a b z : Nat) (ha : a < 8) (hb : b < 8)
    (hz : z/8 = expand (expand start a 2) b 2) : Holds 1 (child (first a) b) z := by
  have h := Refine.expandWindow start a 1 (-↑(a%2)) (-↑(a/2%2)) 0
    (Refine.startWindow _ _) ha
  rw [show 2*(-↑(a%2) : Int)+↑(a%2) = -↑(a%2) by omega,
    show 2*(-↑(a/2%2) : Int)+↑(a/2%2) = -↑(a/2%2) by omega] at h
  unfold Holds
  rw [hz]
  simpa [child,first] using Refine.expandWindow _ b _ _ _ _ h hb

theorem bounds (q : Int) (p : Point) (z : Nat) (h : label q p z) : z < 8 := by
  unfold label outside at h
  omega

theorem unpack (z d : Nat) :
    extend z d / 8 = expand (z/8) d 2 ∧ extend z d % 8 = nextTag (z%8) d := by
  simp only [extend,nextTag]
  split <;> omega

theorem holds_child (q : Int) (p : Point) (z d : Nat)
    (h : Holds q p z) (hd : d < 8) : Holds (2*q) (child p d) (extend z d) := by
  unfold Holds at *
  rw [(unpack z d).1,show 4*(2*q) = 2*(4*q) by omega]
  exact Refine.expandWindow _ d _ _ _ _ h hd

def Good (q : Int) (l : List Nat) : Prop :=
  (∀ z ∈ l, ∃ p, valid q p ∧ label q p (z%8) ∧ Holds q p z) ∧
  (∀ p, valid q p → ∀ b, label q p b → ∃ z ∈ l, z%8 = b ∧ Holds q p z)

theorem good_base : Good 1 base := by
  constructor
  · intro z hz
    obtain ⟨a,ha,b,hb,hl,hw⟩ := (mem_base _).mp hz
    exact ⟨_,initial_valid ha hb,hl,seed a b z ha hb hw⟩
  · intro p hp c hc
    obtain ⟨a,ha,b,hb,rfl⟩ := initial_all hp
    let z := 8*expand (expand start a 2) b 2 + c
    have ct := bounds _ _ _ hc
    have t : z%8 = c := by unfold z; omega
    have u : z/8 = expand (expand start a 2) b 2 := by unfold z; omega
    exact ⟨z,(mem_base _).mpr ⟨a,ha,b,hb,t.symm ▸ hc,u⟩,t,seed _ _ _ ha hb u⟩

theorem good_step (q : Int) (l : List Nat) (h : Good q l) : Good (2*q) (step l) := by
  constructor
  · intro z hz
    obtain ⟨w,hw,d,hd,rfl⟩ := (mem_step _ _).mp hz
    obtain ⟨p,hp,hl,hh⟩ := h.1 w hw
    exact ⟨_,grow hp hd,(next_iff _ _ _ _).mpr ⟨_,hl,(unpack w d).2⟩,
      holds_child _ _ _ _ hh hd⟩
  · intro p hp c hc
    obtain ⟨a,d,ha,hd,rfl⟩ := shrink hp
    obtain ⟨b,hb,rfl⟩ := (next_iff _ _ _ _).mp hc
    obtain ⟨w,hw,t,u⟩ := h.2 a ha b hb
    exact ⟨_,(mem_step _ _).mpr ⟨w,hw,d,hd,rfl⟩,by rw [(unpack _ _).2,t],
      holds_child _ _ _ _ u hd⟩

theorem good_levels (n : Nat) : Good (2^n) (levels n) := by
  induction n with
  | zero => exact good_base
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_comm]
    exact good_step _ _ ih

end OneBit.Geometry
