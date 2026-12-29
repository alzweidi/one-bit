import OneBit.Budget

/-!
integer volume estimates for a hamming ball. a block of n binary choices
costs at most one additional exponent bit when the weight B is at least 2n.
-/
namespace OneBit.Asymptotic
open Budget

theorem ball_mono {m n : Nat} (h : m ≤ n) (k : Nat) : ball m k ≤ ball n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    cases k with
    | zero => simp [ball_zero]
    | succ k => rw [ball]; exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- clear denominators in the generating function estimate at z = 1/B. -/
theorem weighted_bound (m k B : Nat) (pos : 0 < B) :
    ball m k * B^m ≤ (B+1)^m * B^k := by
  induction m generalizing k with
  | zero => simp [ball, Nat.one_le_pow k B pos]
  | succ m ih =>
    cases k with
    | zero =>
      rw [ball_zero, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
      exact Nat.pow_le_pow_left (by omega) _
    | succ k =>
      rw [ball, Nat.pow_succ B m, Nat.pow_succ (B+1) m, ← Nat.mul_assoc, Nat.add_mul,
        Nat.add_mul]
      apply Nat.le_trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (ih (k+1))) (Nat.mul_le_mul_right _ (ih k)))
      rw [Nat.pow_succ B k]
      exact Nat.le_of_eq (by grind)

/-- a discrete estimate for the growth of consecutive powers. -/
theorem envelope (B n : Nat) : (B-n) * (B+1)^n ≤ B * B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (B-(n+1)) * (B+1) ≤ (B-n) * B := by
      by_cases h : n+1 ≤ B
      · rw [show B-n = B-(n+1)+1 by omega, Nat.mul_add, Nat.mul_one,
          Nat.add_mul, Nat.one_mul]
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega : B ≤ n+1), Nat.zero_mul]
        exact Nat.zero_le _
    rw [Nat.pow_succ' (m := B+1), ← Nat.mul_assoc, Nat.pow_succ B n]
    apply Nat.le_trans (Nat.mul_le_mul_right _ step)
    rw [Nat.mul_right_comm, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem one_block (B n : Nat) (pos : 0 < B) (fit : 2*n ≤ B) :
    (B+1)^n ≤ 2*B^n := by
  apply Nat.le_of_mul_le_mul_left _ pos
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show B ≤ 2*(B-n) by omega))
  rw [Nat.mul_assoc, Nat.mul_left_comm B 2]
  exact Nat.mul_le_mul_left _ (envelope B n)

/-- pad to R blocks, with at most n binary choices per block. -/
theorem blocked (m k n R b : Nat) (cover : m ≤ n*R) (fit : 2*n ≤ 2^b) :
    ball m k ≤ 2^(R+b*k) := by
  apply Nat.le_trans (ball_mono cover k)
  have exp := Nat.pow_le_pow_left (one_block (2^b) n (Nat.two_pow_pos _) fit) R
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at exp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.two_pow_pos b) (n := n*R))
  apply Nat.le_trans (weighted_bound _ _ _ (Nat.two_pow_pos _))
  apply Nat.le_trans (Nat.mul_le_mul_right _ exp)
  rw [Nat.pow_add, Nat.pow_mul 2 b k]
  exact Nat.le_of_eq (by ac_rfl)

theorem lt_pow_log (s : Nat) : s < 2^(s.log2+1) := by
  by_cases h : s = 0
  · subst s; exact Nat.two_pow_pos _
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

/-- fixed overhead above the floor of the base-two logarithm of s. -/
def extra (q C : Nat) : Nat := (32*q*C).log2 + 1

theorem volume_bound (s m k C q : Nat) (hq : 0 < q) (hm : m ≤ C*s^3) :
    ball m k ≤ 2^(s^2/(8*q) + 1 + (s.log2 + extra q C)*k) := by
  apply blocked m k (8*q*C*s)
  · have g := Nat.lt_mul_div_succ (s^2) (by omega : 0 < 8*q)
    calc
      m ≤ C*s^3 := hm
      _ = (s^2)*(C*s) := by rw [Nat.pow_succ s 2]; ac_rfl
      _ ≤ (8*q*(s^2/(8*q)+1))*(C*s) := Nat.mul_le_mul_right _ (Nat.le_of_lt g)
      _ = _ := by ac_rfl
  · have hs := Nat.le_of_lt (lt_pow_log s)
    rw [Nat.pow_succ] at hs
    calc
      2*(8*q*C*s) ≤ 2*(8*q*C*(2^s.log2*2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
      _ = 2^s.log2*(32*q*C) := by grind
      _ ≤ 2^s.log2*2^extra q C := Nat.mul_le_mul_left _ (Nat.le_of_lt (lt_pow_log _))
      _ = _ := (Nat.pow_add _ _ _).symm

private theorem overhead {p q r d k S : Nat}
    (hp : p < q) (h : 2*q*(r*k) ≤ p*S) (hr : 4*q*d ≤ r) :
    8*q*(d*k) ≤ S := by
  have a : 2*(r*k) ≤ S := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
    rw [Nat.mul_left_comm q 2, ← Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_of_lt hp))
  calc
    8*q*(d*k) = 2*((4*q*d)*k) := by grind
    _ ≤ 2*(r*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ ≤ S := a

/-- the linear term allows a lower bound for the dimension with boundary loss. -/
theorem exponent {s p q r d k D L J : Nat} (hp : p < q)
    (hk : 2*q*(r*k) ≤ p*s^2) (hd : 4*q*d ≤ r)
    (hs : 2*q*L + 4*q*(J+1) ≤ s) (hD : s^2 ≤ 2*D + L*s) :
    J + (s^2/(8*q) + 1 + (r+d)*k) ≤ D := by
  have a := overhead hp hk hd
  have b := Nat.div_mul_le_self (s^2) (8*q)
  rw [Nat.mul_comm] at b
  have c := Nat.mul_le_mul_right (s^2) hp
  have e := Nat.mul_le_mul_left q hD
  rw [Nat.mul_add, Nat.mul_left_comm q 2] at e
  have f : 2*q*L*s + 4*q*(J+1) ≤ s^2 := by
    have u := Nat.mul_le_mul_right s hs
    rw [Nat.add_mul] at u
    have v := Nat.mul_le_mul_left (4*q*(J+1)) (show 1 ≤ s by
      have pos := Nat.mul_le_mul_left (4*q) (show 1 ≤ J+1 by omega)
      rw [Nat.mul_one] at pos
      omega)
    rw [Nat.mul_one] at v
    rw [Nat.pow_two]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by omega)
  change (p+1)*s^2 ≤ q*s^2 at c
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    at hk a b c e f ⊢
  omega

/-- the rational p/q stands for one minus the tolerance.
using the floor of log₂ s makes the budget weakly larger. -/
def edits (p q s : Nat) : Nat := p*s^2/(2*q*s.log2)

theorem edits_bound {p q s k : Nat} (hk : k ≤ edits p q s) :
    2*q*(s.log2*k) ≤ p*s^2 := by
  rw [← Nat.mul_assoc, Nat.mul_comm _ k]
  exact Nat.mul_le_of_le_div _ _ _ hk

/-- an explicit, deliberately conservative sufficient threshold. -/
def threshold (q C L J : Nat) : Nat :=
  max (2^(4*q*extra q C)) (2*q*L + 4*q*(J+1))

theorem bound {p q C L J s m k D : Nat} (hp : p < q)
    (hs : threshold q C L J ≤ s) (hm : m ≤ C*s^3) (hk : k ≤ edits p q s)
    (hD : s^2 ≤ 2*D + L*s) : 2^J * ball m k ≤ 2^D := by
  obtain ⟨a,b⟩ := Nat.max_le.mp hs
  have pos : 0 < s := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) a
  have hd := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr a
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (volume_bound s m k C q (by omega) hm))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (exponent hp (edits_bound hk) hd b hD)

/-- for every fixed cubic constant, linear loss and requested number of
bits of deficit, all sufficiently large integer sides have at most the
fraction 2^(-J) of the ambient outcomes at any permitted budget. -/
theorem almost_all (p q C L J : Nat) (hp : p < q) :
    ∃ S : Nat, ∀ s ≥ S, ∀ m k D : Nat,
      m ≤ C*s^3 → k ≤ edits p q s → s^2 ≤ 2*D + L*s →
      2^J * ball m k ≤ 2^D := by
  exact ⟨threshold q C L J, fun _ hs _ _ _ hm hk hD => bound hp hs hm hk hD⟩

/-- once the side is large enough the deficit grows quadratically. -/
def tailStart (q C : Nat) : Nat := max (8*q) (2^(4*q*extra q C))

theorem tail {p q C s m k D : Nat} (hp : p < q)
    (hs : tailStart q C ≤ s) (hm : m ≤ C*s^3) (hk : k ≤ edits p q s)
    (hD : s^2 ≤ 2*D) : 2^(s^2/(8*q)) * ball m k ≤ 2^D := by
  obtain ⟨lo,hi⟩ := Nat.max_le.mp hs
  have pos : 0 < s := by omega
  have hd := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr hi
  have budget := edits_bound hk
  have a := overhead hp budget hd
  have b := Nat.div_mul_le_self (s^2) (8*q)
  rw [Nat.mul_comm] at b
  have c : (p+1)*s^2 ≤ q*s^2 := Nat.mul_le_mul_right (s^2) hp
  have e := Nat.mul_le_mul_left q hD
  rw [Nat.mul_left_comm q 2] at e
  have g : 8*q ≤ s^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans lo (by simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega))
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (volume_bound s m k C q (by omega) hm))
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by omega)
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    at budget a b c e ⊢
  omega

end OneBit.Asymptotic
