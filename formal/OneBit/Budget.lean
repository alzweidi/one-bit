import Std

/-!
the hamming ball volume at radius k bounds the number of outcomes of
at most k edits among n distinct nonzero masks. arithmetic on large
parameters is reduced to k multiplications by a kernel-proved identity.
-/
namespace OneBit.Budget
set_option exponentiation.threshold 1024

/-- count binary strings of length n and weight at most k by first bit. -/
def ball : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, k+1 => ball n (k+1) + ball n k

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fac k

def falling : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1) * falling n k

def weighted (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * weighted n k + falling n (k+1)

theorem pascal (n k : Nat) :
    falling (n+1) (k+1) = falling n (k+1) + (k+1) * falling n k := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [falling]
  | succ k ih =>
    cases n with
    | zero => simp [falling]
    | succ n =>
      rw [falling, ih]
      simp only [falling]
      have h := ih n
      rw [falling] at h
      grind

theorem ball_zero (n : Nat) : ball n 0 = 1 := by cases n <;> rfl

theorem scaled (n k : Nat) : weighted n k = fac k * ball n k := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih => simp [weighted, ih, falling, ball, fac]
  | succ n ih =>
    induction k with
    | zero => rfl
    | succ k hk =>
      have h := ih (k+1)
      rw [weighted, ih, fac] at h
      rw [weighted, hk, pascal, fac, ball]
      cases k with
      | zero => simp [fac, ball_zero, falling] at *; omega
      | succ k =>
        have g := ih (k+1)
        rw [weighted, ih, fac] at g
        rw [ball]
        rw [fac] at h ⊢
        grind

theorem below (n k r : Nat) (h : weighted n k < fac k * 2 ^ r) :
    ball n k < 2 ^ r := by
  rw [scaled] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem above (n k r : Nat) (h : fac k * 2 ^ r < weighted n k) :
    2 ^ r < ball n k := by
  rw [scaled] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem eight : ball 17236 3 < 2^40 ∧ 2^40 < ball 17236 4 := by
  exact ⟨below _ _ _ (by decide +kernel), above _ _ _ (by decide +kernel)⟩

theorem sixteen : ball 160928 9 < 2^144 ∧ 2^144 < ball 160928 10 := by
  exact ⟨below _ _ _ (by decide +kernel), above _ _ _ (by decide +kernel)⟩

theorem thirtyTwo : ball 1374256 32 < 2^544 ∧ 2^544 < ball 1374256 33 := by
  exact ⟨below _ _ _ (by decide +kernel), above _ _ _ (by decide +kernel)⟩

theorem fraction : 100000 * ball 1374256 32 < 173 * 2^544 := by
  have h : 100000 * weighted 1374256 32 < fac 32 * (173 * 2^544) := by decide +kernel
  rw [scaled, Nat.mul_left_comm] at h
  exact Nat.lt_of_mul_lt_mul_left h

end OneBit.Budget
