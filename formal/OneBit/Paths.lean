import OneBit.Closure

/-! links between set enumeration and individual choices of digits. -/
namespace OneBit.Closure

@[simp] theorem mem_unique (l : List Nat) (x : Nat) : x ∈ unique l ↔ x ∈ l := by
  simp [unique]

theorem mem_step (l : List Nat) (v : Nat) :
    v ∈ step l ↔ ∃ w ∈ l, ∃ d < 8, extend w d = v := by
  simp [step, digits]

theorem mem_readout (n tag x : Nat) :
    x ∈ effects n tag ↔ ∃ w ∈ levels n, w % 8 = tag ∧
      ∃ d < 8, readFour (w / 8) d = x := by
  simp [effects, select, digits, List.flatMap_map, and_assoc]

/-- a prefix is in most-significant-digit first order. -/
def Valid (ds : List Nat) : Prop := ∀ d ∈ ds, d < 8
def evolve (w : Nat) (ds : List Nat) : Nat := ds.foldl extend w

theorem mem_paths (l : List Nat) (n v : Nat) :
    v ∈ Nat.repeat step n l ↔
    ∃ w ∈ l, ∃ ds : List Nat, ds.length = n ∧ Valid ds ∧ evolve w ds = v := by
  have eq (k : Nat) (l : List Nat) :
      Nat.repeat step k (step l) = step (Nat.repeat step k l) := by
    induction k generalizing l with
    | zero => rfl
    | succ k ih => exact congrArg step (ih l)
  induction n generalizing l with
  | zero =>
    simp [Nat.repeat, evolve, Valid]
  | succ n ih =>
    rw [Nat.repeat, ← eq n l]
    apply (ih (step l)).trans
    constructor
    · rintro ⟨w, hw, ds, hn, hd, rfl⟩
      obtain ⟨z, hz, d, h, rfl⟩ := (mem_step _ _).mp hw
      exact ⟨z,hz,d::ds,by simp [hn],by simpa [Valid, h] using hd,rfl⟩
    · rintro ⟨w, hw, ds, hn, hd, rfl⟩
      cases ds with
      | nil => contradiction
      | cons d ds =>
        exact ⟨extend w d,(mem_step _ _).mpr ⟨w,hw,d,hd d (by simp),rfl⟩,
          ds, Nat.succ.inj hn,fun x hx => hd x (by simp [hx]),rfl⟩

theorem mem_levels (n v : Nat) :
    v ∈ levels n ↔ ∃ w ∈ base, ∃ ds : List Nat,
      ds.length = n ∧ Valid ds ∧ evolve w ds = v := by
  have levels_eq : levels n = Nat.repeat step n base := by
    induction n with
    | zero => rfl
    | succ n ih => rw [levels, ih, Nat.repeat]
  rw [levels_eq, mem_paths]

theorem matching_window (k w : Nat) (hw : w ∈ origin (3+k+3)) :
    ∃ v ∈ shifted (3+k), restrictSix v = restrictSix w := by
  have hs := restrictions_close k
  apply Classical.byContradiction
  intro hn
  have h : restrictSix w ∈ missing (3+k) := by
    simp [missing, List.mem_map, hn]
    exact ⟨w,hw,rfl⟩
  rw [hs] at h
  contradiction

end OneBit.Closure
