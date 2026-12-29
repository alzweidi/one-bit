import OneBit.AsymptoticBase
import OneBit.GeneralAll

/-!
apply the volume estimate to the exact catalogue of single-edit masks.
membership is characterised with positive ages and repeated choices.
-/
namespace OneBit.Asymptotic
open General Geometry Wave Budget

def inputs (w h : Int) : List (Mask w h) := masks (least w h) w h

theorem blank_mem (w h : Int) : blank ∈ inputs w h := by
  let n := least w h
  let q := quarter 0 (n+1)
  let p : Point := ⟨q,q,0⟩
  have qsize : 2^(n+1) ≤ q := quarter_size _ _
  have qpos : (0:Int) < 2^(n+1) := Int.pow_pos (by decide)
  obtain ⟨_,ws,hs⟩ := radius_fits w h
  change w ≤ 2*2^(n+1) at ws
  change h ≤ 2*2^(n+1) at hs
  have vp : valid q p := by simp only [valid,p]; omega
  have far : outside q p := Or.inr (Or.inl (Int.le_refl _))
  have ext := distant_exterior (by omega : w ≤ 2*q) (by omega : h ≤ 2*q) far
  apply (mem_masks n w h _).mpr
  apply (exact_distant 0 n w h Z ws hs _).mp
  refine ⟨p,vp,far,?_⟩
  funext a b
  unfold General.read
  rw [Readout.difference_eq]
  exact clears (by omega) (by omega) vp ext a.property b.property

local instance (w h : Int) : DecidableEq (Mask w h) := maskEq w h

/-- one representative per outcome, including the empty choice. -/
def limited (w h : Int) (k : Nat) : List (Mask w h) :=
  prune (choices combine blank ((inputs w h).erase blank) k)

theorem limited_nodup (w h : Int) (k : Nat) : (limited w h k).Nodup :=
  nodup_prune _

theorem limited_size (w h : Int) (k : Nat) :
    (limited w h k).length ≤ ball ((inputs w h).length - 1) k := by
  have subset : limited w h k ⊆ choices combine blank ((inputs w h).erase blank) k :=
    fun {_} e => (mem_prune _ _).mp e
  have le := (limited_nodup w h k).length_le_of_subset subset
  rw [choices_length, List.length_erase_of_mem (blank_mem w h)] at le
  exact le

theorem limited_iff {w h : Int} {P : Mask w h → Prop}
    (rep : ∀ x, P x ↔ x ∈ inputs w h) (k : Nat) (m : Mask w h) :
    m ∈ limited w h k ↔ atMost combine blank P k m := by
  rw [limited,mem_prune]
  constructor
  · exact choices_sound _ _ (fun x e => (rep x).mpr (List.mem_of_mem_erase e))
  · apply choices_complete _ _ cancel_choice commute neutral
    intro x hx
    by_cases he : x = blank
    · exact .inl he
    · exact .inr ((List.mem_erase_of_ne he).mpr ((rep x).mp hx))

/-- the same bounded catalogue describes both edit policies. -/
theorem positive_masks (b k : Nat) (w h : Int) (u : Grid)
    (side : 128*radius w h ≤ 2^b) (m : Mask w h) :
    (atMost combine blank (positive ((2:Int)^b/4) w h (outside ((2:Int)^b/4)) u) k m ↔
      m ∈ limited w h k) ∧
    (atMost combine blank (positive ((2:Int)^b/4) w h (exterior w h) u) k m ↔
      m ∈ limited w h k) := by
  have a := (all_rectangles w h).2.2 b side u
  exact ⟨(limited_iff (fun x => (a x).1) k m).symm,
    (limited_iff (fun x => (a x).2) k m).symm⟩

/-- both readout axes have the same initial parity. the two factors on
each phase therefore agree, giving the sum of two squares less one. -/
def squareDimension (s : Nat) : Nat :=
  ((s+1)/2)^2 + ((s+2)/2)^2 - 1

theorem square_lower (s : Nat) : s^2 ≤ 2 * squareDimension s := by
  let a := s/2
  have b : (s+2)/2 = a+1 := by unfold a; omega
  have c : (a+1)^2 = a^2 + 2*a + 1 := by grind
  unfold squareDimension
  rw [b,c]
  have e : s = 2*a ∨ s = 2*a+1 := by unfold a; omega
  rcases e with he|ho
  · have h : (s+1)/2 = a := by omega
    rw [h,he,show (2*a)^2 = 4*a^2 by grind]
    omega
  · have h : (s+1)/2 = a+1 := by omega
    rw [h,c,ho,show (2*a+1)^2 = 4*a^2+4*a+1 by grind]
    omega

theorem radius_le (s : Nat) (hs : 2 ≤ s) : (radius s s).toNat ≤ s := by
  have e : radius s s = ↑((2:Nat)^(((s-1).log2-1)+1)) := by
    simp [radius,least]
  rw [e, Int.toNat_natCast]
  by_cases h : 1 ≤ (s-1).log2
  · rw [Nat.sub_add_cancel h]
    exact Nat.le_trans ((Nat.le_log2 (by omega : s-1 ≠ 0)).mp (Nat.le_refl _)) (by omega)
  · rw [show (s-1).log2-1+1 = 1 by omega, Nat.pow_one]
    exact hs

theorem cubic (s : Nat) (hs : 2 ≤ s) :
    (inputs s s).length - 1 ≤ 1417*s^3 := by
  have h : (inputs s s).length ≤ 1417*(radius s s).toNat^3 := (all_rectangles s s).2.1
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans h
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (radius_le s hs) _)))

/-- a uniform statement in the board size and in the background.
for any fixed rational margin below one the deficit in bits eventually
exceeds every prescribed constant, over all integer readout sizes. -/
theorem square_masks (p q J : Nat) (hp : p < q) :
    ∃ S : Nat, ∀ s ≥ S, ∀ k ≤ edits p q s,
      (limited s s k).Nodup ∧
      2^J * (limited s s k).length ≤ 2^squareDimension s ∧
      ∀ b : Nat, 128*radius s s ≤ 2^b → ∀ u : Grid, ∀ m : Mask s s,
        (atMost combine blank (positive ((2:Int)^b/4) s s (outside ((2:Int)^b/4)) u) k m ↔
          m ∈ limited s s k) ∧
        (atMost combine blank (positive ((2:Int)^b/4) s s (exterior s s) u) k m ↔
          m ∈ limited s s k) := by
  refine ⟨max 2 (threshold q 1417 0 J), ?_⟩
  intro s hs k hk
  obtain ⟨lo,hi⟩ := Nat.max_le.mp hs
  refine ⟨limited_nodup _ _ _,?_,fun b hb u => positive_masks b k _ _ u hb⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (limited_size _ _ _))
  exact bound hp hi (cubic s lo) hk (by simpa using square_lower s)

end OneBit.Asymptotic
