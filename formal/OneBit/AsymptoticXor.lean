import OneBit.Asymptotic

/-!
a finite list for all sums using at most k entries of a catalogue.
a repeated choice is allowed in the semantic definition. cancellation
makes the enumeration by subsets complete.
-/
namespace OneBit.Asymptotic
open Budget
variable {α : Type} (op : α → α → α) (z : α)

def choices : List α → Nat → List α
  | [], _ => [z]
  | _::_, 0 => [z]
  | x::xs, k+1 => choices xs (k+1) ++ (choices xs k).map (op x)

def atMost (P : α → Prop) (k : Nat) (m : α) : Prop :=
  ∃ l : List α, l.length ≤ k ∧ (∀ x ∈ l, P x) ∧ l.foldr op z = m

theorem choices_length (l : List α) (k : Nat) :
    (choices op z l k).length = ball l.length k := by
  induction l generalizing k with
  | nil => simp [choices,ball]
  | cons x xs ih =>
    cases k with
    | zero => simp [choices,ball]
    | succ k => simp [choices,ball,ih]

theorem mem_cons (a m : α) (l : List α) (k : Nat) :
    m ∈ choices op z (a::l) k ↔
    m ∈ choices op z l k ∨ (0 < k ∧ ∃ y ∈ choices op z l (k-1), op a y = m) := by
  cases k with
  | zero => cases l <;> simp [choices]
  | succ k => simp [choices]

theorem choices_mono (l : List α) {k r : Nat} (h : k ≤ r) {m : α}
    (hm : m ∈ choices op z l k) : m ∈ choices op z l r := by
  induction l generalizing k r m with
  | nil => simpa [choices] using hm
  | cons a l ih =>
    rw [mem_cons] at hm ⊢
    rcases hm with hm|⟨p,y,hy,e⟩
    · exact .inl (ih h hm)
    · exact .inr ⟨by omega,y,ih (by omega) hy,e⟩

theorem choices_zero (l : List α) (k : Nat) : z ∈ choices op z l k := by
  induction l with
  | nil => simp [choices]
  | cons a l ih => exact (mem_cons _ _ _ _ _ _).mpr (.inl ih)

/-- toggling a chosen entry either inserts it or removes its earlier copy. -/
theorem toggle (invol : ∀ x y, op x (op x y) = y)
    (comm : ∀ x y a, op x (op y a) = op y (op x a))
    {x : α} {l : List α} (hx : x ∈ l) {k : Nat} {m : α} (hm : m ∈ choices op z l k) :
    op x m ∈ choices op z l (k+1) := by
  induction l generalizing k m with
  | nil => contradiction
  | cons a l ih =>
    rw [mem_cons] at hm ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases hm with h | ⟨_,y,hy,rfl⟩
      · exact .inr ⟨by omega, m, h, rfl⟩
      · rw [invol]
        exact .inl (choices_mono op z l (by omega) hy)
    · rcases hm with h | ⟨hk,y,hy,rfl⟩
      · exact .inl (ih hx h)
      · have g := ih hx hy
        rw [show k-1+1 = k by omega] at g
        exact .inr ⟨by omega, _, g, comm _ _ _⟩

theorem choices_sound {P : α → Prop} {l : List α} (source : ∀ x ∈ l, P x)
    {k : Nat} {m : α} (hm : m ∈ choices op z l k) : atMost op z P k m := by
  induction l generalizing k m with
  | nil =>
    simp [choices] at hm
    exact ⟨[],by simp,by simp,hm.symm⟩
  | cons a l ih =>
    have src : ∀ x ∈ l, P x := fun x h => source x (by simp [h])
    rcases (mem_cons _ _ _ _ _ _).mp hm with hm|⟨hk,y,hy,rfl⟩
    · exact ih src hm
    · obtain ⟨xs,hs,all,rfl⟩ := ih src hy
      refine ⟨a::xs,by simp; omega,?_,rfl⟩
      intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact source _ (by simp)
      · exact all x h

theorem choices_complete (invol : ∀ x y, op x (op x y) = y)
    (comm : ∀ x y a, op x (op y a) = op y (op x a))
    (neutral : ∀ y, op z y = y) {P : α → Prop} {l : List α}
    (source : ∀ x, P x → x = z ∨ x ∈ l)
    {k : Nat} {m : α} (hm : atMost op z P k m) : m ∈ choices op z l k := by
  obtain ⟨xs,len,all,rfl⟩ := hm
  apply choices_mono op z l len
  clear len
  induction xs with
  | nil => exact choices_zero _ _ _ _
  | cons x xs ih =>
    have h := ih (fun y hy => all y (by simp [hy]))
    rw [List.foldr_cons,List.length_cons]
    rcases source x (all x (by simp)) with rfl|hx
    · rw [neutral]
      exact choices_mono _ _ _ (Nat.le_succ _) h
    · exact toggle _ _ invol comm hx h

end OneBit.Asymptotic
