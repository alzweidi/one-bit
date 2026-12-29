import OneBit.GeneralFour
import OneBit.AsymptoticBase

/-! a chronological schedule with an arbitrary number of positive-age edits.
    the first segment starts at age n and advances to the oldest event.
    events at a common age have no intervening ticks. -/
namespace OneBit.GeneralHistory
open Geometry Wave General Asymptotic

def event (q : Int) (region : Point → Prop) (p : Point) : Prop :=
  -2*q ≤ p.x ∧ p.x < 2*q ∧ -2*q ≤ p.y ∧ p.y < 2*q ∧ 0 < p.t ∧ region p

def ordered (n : Nat) (ps : List Point) : Prop :=
  (∀ p ∈ ps, p.t ≤ n) ∧ ps.Pairwise (fun p r => r.t ≤ p.t)

def execute (q : Int) : Nat → Grid → List Point → Grid
  | n, u, [] => board (odd n) u n
  | n, u, p::ps =>
    let v := board (odd n) u (n-p.t)
    execute q p.t (plus v (GeneralFour.impulseAt q p)) ps

def change (q : Int) (n : Nat) (u : Grid) (ps : List Point) : Grid :=
  plus (execute q n u ps) (board (odd n) u n)

def crop (w h : Int) (v : Grid) : Mask w h := fun a b => v a.val b.val

def schedule (q w h : Int) (region : Point → Prop) (u : Grid) (k : Nat) (m : Mask w h) : Prop :=
  ∃ n ps, ps.length ≤ k ∧ ordered n ps ∧ (∀ p ∈ ps, event q region p) ∧
    crop w h (change q n u ps) = m

/-- the initial state before the first event can be unrelated to the reference
    background used to evaluate individual impulses. -/
theorem superposition (q : Int) (n : Nat) (u reference : Grid) (ps : List Point)
    (time : ordered n ps) :
    execute q n u ps = plus (board (odd n) u n)
      ((ps.map fun p => Readout.difference (4*q) p.x p.y p.t reference).foldr plus Z) := by
  induction ps generalizing n u with
  | nil => simp [execute]
  | cons p ps ih =>
    have first := time.1 p (by simp)
    have tail : ordered p.t ps := List.pairwise_cons.mp time.2
    rw [execute, ih _ _ tail, linear, GeneralFour.suffix _ _ _ first,
      List.map_cons, List.foldr_cons, Readout.difference_eq, assoc]
    rfl

theorem fold_crop (q w h : Int) (u : Grid) (ps : List Point) :
    crop w h ((ps.map fun p => Readout.difference (4*q) p.x p.y p.t u).foldr plus Z) =
      (ps.map fun p => read q w h p u).foldr combine blank := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

theorem schedule_mask (q w h : Int) (n : Nat) (u : Grid) (ps : List Point)
    (time : ordered n ps) :
    crop w h (change q n u ps) = (ps.map fun p => read q w h p u).foldr combine blank := by
  rw [change, superposition q n u u ps time, cancel, fold_crop]

theorem observed (q w h : Int) (u : Grid) (region : Point → Prop) (k : Nat) (m : Mask w h)
    (s : schedule q w h region u k m) : atMost combine blank (positive q w h region u) k m := by
  obtain ⟨n,ps,len,time,ev,rfl⟩ := s
  refine ⟨ps.map fun p => read q w h p u, by rwa [List.length_map], ?_,
    (schedule_mask q w h n u ps time).symm⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,b,c,d,e,f⟩ := ev p hp
  exact ⟨p,a,b,c,d,e,f,rfl⟩


/-- any list of achievable effects has simultaneous source and age witnesses. -/
theorem witnesses (q w h : Int) (u : Grid) (region : Point → Prop) (xs : List (Mask w h))
    (all : ∀ x ∈ xs, positive q w h region u x) :
    ∃ ps : List Point, (∀ p ∈ ps, event q region p) ∧ (ps.map fun p => read q w h p u) = xs := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨p,a,b,c,d,e,f,rfl⟩ := all x (by simp)
    obtain ⟨ps,ev,eq⟩ := ih (fun y h => all y (by simp [h]))
    refine ⟨p::ps,?_,by rw [List.map_cons,eq]⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact ⟨a,b,c,d,e,f⟩
    · exact ev _ h

theorem perm_fold {w h : Int} {xs ys : List (Mask w h)} (e : xs.Perm ys) :
    xs.foldr combine blank = ys.foldr combine blank := by
  induction e with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap => exact commute _ _ _
  | trans _ _ a b => exact a.trans b

def before (p r : Point) : Bool := decide (r.t ≤ p.t)

theorem sorted (ps : List Point) : ∃ n, ordered n (ps.mergeSort before) := by
  have pair : (ps.mergeSort before).Pairwise (fun p r => r.t ≤ p.t) := by
    have h := List.pairwise_mergeSort (le := before)
      (by intro a b c; simp [before]; omega)
      (by intro a b; simp [before]; omega) ps
    simpa [before] using h
  cases e : ps.mergeSort before with
  | nil => exact ⟨0, by simp [ordered]⟩
  | cons p tail =>
    rw [e] at pair
    refine ⟨p.t,?_,pair⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp pair).1 _ h

/-- sorting recovers a single physical execution with the same final mask. -/
theorem realise (q w h : Int) (u : Grid) (region : Point → Prop) (k : Nat) (m : Mask w h)
    (s : atMost combine blank (positive q w h region u) k m) :
    schedule q w h region u k m := by
  obtain ⟨xs,len,all,rfl⟩ := s
  obtain ⟨ps,ev,rfl⟩ := witnesses q w h u region xs all
  obtain ⟨n,time⟩ := sorted ps
  refine ⟨n,ps.mergeSort before,?_,time,?_,?_⟩
  · rw [List.length_mergeSort]
    rwa [List.length_map] at len
  · intro p hp
    exact ev p (List.mem_mergeSort.mp hp)
  · rw [schedule_mask q w h n u _ time]
    exact perm_fold ((List.mergeSort_perm ps before).map _)

theorem exact (q w h : Int) (u : Grid) (region : Point → Prop) (k : Nat) (m : Mask w h) :
    schedule q w h region u k m ↔ atMost combine blank (positive q w h region u) k m :=
  ⟨observed q w h u region k m, realise q w h u region k m⟩

end OneBit.GeneralHistory
