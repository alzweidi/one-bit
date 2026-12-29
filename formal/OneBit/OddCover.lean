import OneBit.OddSeed
import OneBit.OddRead
import OneBit.Sets
import OneBit.Checked

/-! distant windows enter the existing closed table after at most one more
    doubling from side twelve. a failed search merely costs eight more
    searches. only a successful comparison can admit a word. -/
namespace OneBit.Odd
open Geometry Closure Refine

private def search (w : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    let mid := (lo+hi)/2
    if Table.value mid < w then search w n (mid+1) hi else search w n lo mid

private def found (w : Nat) : Bool :=
  let i := search w 11 0 Table.size
  i < Table.size && Table.value i == w

private def covered (w : Nat) : Bool :=
  found w || Table.every 0 (fun d => found (expand w d 2)) 8

private def digit (x y : Int) (t : Nat) : Nat :=
  (x%2).toNat + 2*(y%2).toNat + 4*(t%2)

private def twelve (x y : Int) (t : Nat) : Nat :=
  let w := Odd.seed (x/4) (y/4) (t/4)
  expand (expand w (digit (x/2) (y/2) (t/2)) 2) (digit x y t) 2

private def sample (i t : Nat) : Bool :=
  let x := (i%12 : Nat)
  let y := i/12
  (3 ≤ x && x < 9 && 3 ≤ y && y < 9) || covered (twelve (↑x-6) (↑y-6) t)

private def site (i : Nat) : Bool := Table.every 0 (sample i) 48

section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

-- check one spatial row at a time to bound the kernel's working set.
private def strip (j : Nat) := Table.every (12*j) site 12
private theorem all_rows (j : Nat) (hj : j < 12) : strip j = true := by
  have rows : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases rows with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end

-- each spatial point on side twelve has 48 time residues to check.
private theorem covers12 {p : Point} (v : Spatial 3 p) (far : outside 3 p) :
    covered (twelve p.x p.y (p.t%48)) = true := by
  let j := (p.y+6).toNat
  let i := 12*j+(p.x+6).toNat
  unfold Spatial at v
  unfold outside at far
  have rows := all_rows j (by unfold j; omega)
  unfold strip at rows
  have line := Table.holds rows i (by unfold i; omega) (by unfold i; omega)
  unfold site at line
  have s := Table.holds line (p.t%48) (by omega) (by omega)
  have hx : (↑(i%12) : Int)-6 = p.x := by unfold i; omega
  have hy : (↑(i/12) : Int)-6 = p.y := by unfold i j; omega
  simp only [sample, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hx, hy] at s
  exact s.resolve_left (by omega)

private theorem half {w : Nat} {N x y : Int} {t : Nat}
    (h : Window w N (x/2) (y/2) (t/2)) :
    Window (expand w (digit x y t) 2) (2*N) x y t := by
  have g := expandWindow _ (digit x y t) _ _ _ _ h (by unfold digit; omega)
  unfold digit at *
  refine Eq.mp ?_ g
  congr 1 <;> omega

private theorem at_twelve (x y : Int) (t : Nat) :
    Window (twelve x y (t%48)) 12 x y t := by
  have s := seed_window (x/2/2) (y/2/2) (t/2/2)
  rw [seed_mod_time] at s
  have g := half (x:=x) (y:=y) (t:=t) (half s)
  unfold twelve
  rw [show t%48/4 = t/2/2%12 by omega,
      show x/4 = x/2/2 by omega, show y/4 = y/2/2 by omega]
  unfold digit at *
  rw [show t%48/2%2 = t/2%2 by omega, show t%48%2 = t%2 by omega]
  exact g

private theorem present {w : Nat} (h : found w = true) :
    ∃ i, i < Table.size ∧ Table.value i = w := by
  exact ⟨search w 11 0 Table.size, by simpa [found] using h⟩

private theorem successor {w d : Nat} (h : covered w = true) (hd : d < 8) :
    ∃ i, i < Table.size ∧ Table.value i = expand w d 2 := by
  rw [covered, Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨i, hi, rfl⟩ := present h
    have step := Table.entry Table.checked hi hd
    exact ⟨_, step.1, step.2.1⟩
  exact present (Table.holds h d (by omega) hd)

theorem parent {q : Int} {p : Point} (v : Spatial (2*q) p) (far : outside (2*q) p) :
    ∃ a d, Spatial q a ∧ outside q a ∧ d < 8 ∧ p = child a d := by
  rcases p with ⟨x,y,t⟩
  refine ⟨⟨x/2,y/2,t/2⟩, digit x y t, ?_⟩
  simp only [Spatial, outside, digit, child, Point.mk.injEq] at *
  omega

/-- all distant windows from side 24 onwards belong to the dyadic table.
    the age of the impulse has no upper bound. -/
theorem distant_window (k : Nat) {p : Point}
    (v : Spatial (6*2^k) p) (far : outside (6*2^k) p) :
    ∃ i, i < Table.size ∧ Window (Table.value i) (4*(6*2^k)) p.x p.y p.t := by
  induction k generalizing p with
  | zero =>
    rw [show (6: Int)*2^0 = 2*3 by rfl] at v far ⊢
    obtain ⟨a,d,va,fa,hd,rfl⟩ := parent v far
    obtain ⟨i,hi,eq⟩ := successor (covers12 va fa) hd
    refine ⟨i,hi,?_⟩
    rw [eq]
    exact expandWindow _ _ _ _ _ _ (at_twelve a.x a.y a.t) hd
  | succ k ih =>
    rw [show (6:Int)*2^(k+1) = 2*(6*2^k) by rw [Int.pow_succ]; omega] at v far ⊢
    obtain ⟨a,d,va,fa,hd,rfl⟩ := parent v far
    obtain ⟨i,hi,h⟩ := ih va fa
    have step := Table.entry Table.checked hi hd
    refine ⟨_,step.1,?_⟩
    rw [step.2.1, show (4:Int)*(2*(6*2^k)) = 2*(4*(6*2^k)) by omega]
    exact expandWindow _ _ _ _ _ _ h hd

end OneBit.Odd
