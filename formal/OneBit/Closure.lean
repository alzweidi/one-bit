import OneBit.Finite
import OneBit.Restrictions

namespace OneBit.Closure

/-- a single equality at consecutive levels suffices. -/
theorem iterate_fixed {α : Type} (u : Nat → α) (f : α → α)
    (recurrence : ∀ n, u (n+1) = f (u n)) (b : Nat) (closed : u (b+1) = u b)
    (k : Nat) : u (b+k) = u b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, recurrence, ih, ← recurrence, closed]

theorem certificate :
    levels 6 = levels 5 ∧ select 0 (levels 5) = select 1 (levels 5) ∧
    (select 0 (levels 5)).length = 1417 ∧ (allWindows 5).length = 1449 ∧
    (select 0 (levels 4)).length = 1369 := Table.closure

theorem fixed (k : Nat) : levels (5+k) = levels 5 :=
  iterate_fixed levels step (fun _ => rfl) 5 certificate.1 k

theorem coarse_equality (k : Nat) :
    select 0 (levels (5+k)) = select 1 (levels (5+k)) ∧
    (select 0 (levels (5+k))).length = 1417 := by
  rw [fixed]
  exact ⟨certificate.2.1, certificate.2.2.1⟩

/-- arbitrary terminal observations of an eight-child tree. repetitions
are retained, so its length bounds the number of distinct observations. -/
def descendants {α : Type} (f : Nat → α → Nat → α) : Nat → List α → List α
  | 0, l => l
  | n+1, l => (descendants f n l).flatMap (fun a => digits.map (f n a))

theorem eightfold {α : Type} (h : α → Nat → α) (l : List α) :
    (l.flatMap (fun a => digits.map (h a))).length = l.length * 8 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons]
    change 8 + _ = _
    omega

theorem tree_size {α : Type} (f : Nat → α → Nat → α) (l : List α) (n : Nat) :
    (descendants f n l).length = l.length * 8 ^ n := by
  induction n with
  | zero => simp [descendants]
  | succ n ih => rw [descendants, eightfold, ih, Nat.pow_succ, Nat.mul_assoc]

theorem cubic (f : Nat → Nat → Nat → Nat) (n k : Nat) :
    (descendants f n (select 0 (levels (5+k)))).length = 1417 * (2 ^ n) ^ 3 := by
  rw [tree_size, (coarse_equality k).2, ← Nat.pow_mul, Nat.mul_comm n 3, Nat.pow_mul]

theorem shifts_cert :
    origin 9 = origin 8 ∧ shifted 6 = shifted 5 ∧
    (missing 2).length = 2 ∧ missing 3 = [] ∧ missing 4 = [] ∧ missing 5 = [] := Table.restriction

theorem restrictions_close (k : Nat) : missing (3+k) = [] := by
  obtain ⟨o, s, _, h3, h4, h5⟩ := shifts_cert
  match k with
  | 0 => exact h3
  | 1 => exact h4
  | j+2 =>
    have ho := iterate_fixed origin (fun l => unique (l.flatMap fun w =>
      [expand w 0 2, expand w 4 2])) (fun _ => rfl) 8 o j
    have hs := iterate_fixed shifted (fun l => unique (l.flatMap fun w =>
      digits.map fun d => expand w d 2)) (fun _ => rfl) 5 s j
    unfold missing at h5 ⊢
    rw [show 3 + (j+2) = 5+j by omega, show 5+j+3 = 8+j by omega, ho, hs]
    exact h5

theorem early :
    (effects 0 0).length = 129 ∧ (effects 0 1).length = 129 ∧
    (effects 1 0).length = 441 ∧ (effects 1 1).length = 607 ∧
    (effects 2 0).length = 1011 ∧ (effects 2 1).length = 1027 := Table.early_counts

theorem plateau :
    effects 3 1 = effects 3 0 ∧ effects 4 0 = effects 3 0 ∧
    effects 4 1 = effects 3 0 ∧ effects 5 0 = effects 3 0 ∧
    (effects 3 0).length = 1147 := Table.stable

/-- for the specified 4x4 digit readout both complete sorted mask sets
are constant on all sides 64 * 2^k. -/
theorem stable_four (k : Nat) :
    effects (3+k) 0 = effects 3 0 ∧ effects (3+k) 1 = effects 3 0 := by
  obtain ⟨a,b,c,d,_⟩ := plateau
  match k with
  | 0 => exact ⟨rfl,a⟩
  | 1 => exact ⟨b,c⟩
  | j+2 =>
    rw [show 3+(j+2) = 5+j by omega]
    unfold effects at d ⊢
    rw [fixed, ← certificate.2.1]
    exact ⟨d,d⟩

theorem count_four (k : Nat) :
    (effects (3+k) 0).length = 1147 ∧ (effects (3+k) 1).length = 1147 := by
  rw [(stable_four k).1, (stable_four k).2]
  exact ⟨plateau.2.2.2.2, plateau.2.2.2.2⟩

/-- bounds for a single parent request, including the neighbouring
coefficient when the fine coordinate is odd. -/
theorem fits (w u d : Int) (_hw : 1 ≤ w) (hu : -(w / 2) ≤ u)
    (hv : u ≤ (w+1)/2 + 1) (hd : 0 ≤ d) (he : d ≤ 1) :
    -((w+3)/4) ≤ (u+d)/2 ∧ (u+d+1)/2 ≤ (w+3)/4+1 := by omega

theorem stays_inside (w x : Int) (_hw : 1 ≤ w) (hx : -((w+1)/2) ≤ x)
    (hy : x < w/2) : -((w+3)/4) ≤ x/2 ∧ x/2 < (w+3)/4 := by omega

/-- a near source shifted by a matching high prefix lands in the
distant region, using unsigned coordinates for its negative. -/
theorem far_shift (N L s d : Int) (hL : 8*L ≤ N) (hs : -L ≤ s)
    (ht : s < L) (hd : 3*N ≤ 8*d) (he : 8*d < 5*N) :
    N < 4*(d-s) ∧ 4*(d-s) ≤ 3*N := by omega

end OneBit.Closure
