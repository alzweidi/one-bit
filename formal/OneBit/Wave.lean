import Std

/-! the alternating tile automaton as a wave on integer-indexed boolean fields.
    all sums are xor. periodic fields model tori without choosing representatives. -/
namespace OneBit.Wave

abbrev Grid := Int → Int → Bool
def Z : Grid := fun _ _ => false
def plus (u v : Grid) : Grid := fun x y => u x y ^^ v x y
local infixl:65 " ⊞ " => plus
instance : Std.Associative plus := ⟨by intros; funext x y; exact Bool.xor_assoc ..⟩
instance : Std.Commutative plus := ⟨by intros; funext x y; exact Bool.xor_comm ..⟩
@[simp] theorem zz (u : Grid) : u ⊞ u = Z := by funext x y; simp [plus, Z]
@[simp] theorem lz (u : Grid) : Z ⊞ u = u := by funext x y; simp [plus, Z]
@[simp] theorem rz (u : Grid) : u ⊞ Z = u := by funext x y; simp [plus, Z]
theorem swap (u v : Grid) : u ⊞ v = v ⊞ u := by ac_rfl
theorem assoc (u v w : Grid) : (u ⊞ v) ⊞ w = u ⊞ (v ⊞ w) := by ac_rfl
@[simp] theorem cancel (u v : Grid) : (u ⊞ v) ⊞ u = v := by rw [swap u v, assoc, zz, rz]
@[simp] theorem cancel' (u v : Grid) : (u ⊞ v) ⊞ v = u := by rw [assoc, zz, rz]

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def X (d : Int) (u : Grid) : Grid := fun x y => u (x+d) y ^^ u (x-d) y
def Y (d : Int) (u : Grid) : Grid := fun x y => u x (y+d) ^^ u x (y-d)
def H (u : Grid) : Grid := X 1 (Y 1 u)

theorem Hplus (u v : Grid) : H (u ⊞ v) = H u ⊞ H v := by
  funext x y
  simp only [H, X, Y, plus]
  ac_rfl
@[simp] theorem Hz : H Z = Z := rfl

/-! ## tile update and the parity wave -/

def odd (x : Int) : Bool := x%2 == 1
@[simp] theorem odd_succ (x : Int) : odd (x+1) = !odd x := by
  apply Bool.eq_iff_iff.mpr; simp [odd]; omega
@[simp] theorem odd_pred (x : Int) : odd (x-1) = !odd x := by
  apply Bool.eq_iff_iff.mpr; simp [odd]; omega

def tile (u : Grid) : Grid := fun x y =>
  (u x y ^^ u (x+1) y) ^^ (u x (y+1) ^^ u (x+1) (y+1))

def emit (p : Bool) (u : Grid) : Grid := fun x y =>
  if odd x = p ∧ odd y = p then tile u x y else false

def spread (u : Grid) : Grid := fun x y =>
  (u x y ^^ u (x-1) y) ^^ (u x (y-1) ^^ u (x-1) (y-1))

def tick (p : Bool) (u : Grid) : Grid := u ⊞ spread (emit p u)

theorem spreadPlus (u v : Grid) : spread (u ⊞ v) = spread u ⊞ spread v := by
  funext x y; simp only [plus, spread]; ac_rfl

theorem emitPlus (p : Bool) (u v : Grid) : emit p (u ⊞ v) = emit p u ⊞ emit p v := by
  funext x y; simp only [plus, emit, tile]; split <;> first | rfl | ac_rfl

theorem tileSpread (u : Grid) : tile (spread u) = H u := by
  funext x y
  simp only [tile, spread, Int.add_sub_cancel, H, X, Y]
  have canc (a b : Bool) : (a ^^ (a ^^ b)) = b := by simp
  simp [Bool.xor_left_comm, Bool.xor_comm, canc]

theorem diagonal (b p : Bool) (u : Grid) :
    emit b (spread (emit p u)) = if b = p then Z else H (emit p u) := by
  funext x y
  simp only [emit, tileSpread]
  cases b <;> cases p <;> simp [Z, H, X, Y, emit] <;>
    cases odd x <;> cases odd y <;> simp

theorem unchanged (p : Bool) (u : Grid) : emit p (tick p u) = emit p u := by
  simp [tick, emitPlus, diagonal]

theorem crossing (p : Bool) (u : Grid) :
    emit (!p) (tick p u) = emit (!p) u ⊞ H (emit p u) := by
  simp [tick, emitPlus, diagonal]

def phase (p : Bool) : Nat → Bool
| 0 => p
| n+1 => !(phase p n)

def board (p : Bool) (u : Grid) : Nat → Grid
| 0 => u
| n+1 => tick (phase p n) (board p u n)

def wave (p : Bool) (u : Grid) (n : Nat) : Grid :=
  emit (phase p n) (board p u n)

theorem recurrence (p : Bool) (u : Grid) (n : Nat) :
    wave p u (n+2) = H (wave p u (n+1)) ⊞ wave p u n := by
  unfold wave
  rw [phase, board, crossing, phase, Bool.not_not, board, unchanged, swap]

def F : Nat → Grid → Grid
| 0, _ => Z
| 1, u => u
| n+2, u => H (F (n+1) u) ⊞ F n u

def A : Nat → Grid → Grid
| 0, _ => Z
| n+1, u => A n u ⊞ F (n+1) u

@[elab_as_elim] theorem twoStep {P : Nat → Prop} (zero : P 0) (one : P 1)
    (more : ∀ n, P n → P (n+1) → P (n+2)) (n : Nat) : P n := by
  suffices P n ∧ P (n+1) from this.1
  induction n with
  | zero => exact ⟨zero, one⟩
  | succ n i => exact ⟨i.2, more n i.1 i.2⟩

theorem solution (p : Bool) (u : Grid) (n : Nat) :
    wave p u n = F (n+1) (emit p u) ⊞ F n (emit (!p) u) := by
  induction n using twoStep with
  | zero => simp [wave, F, board, phase]
  | one => simp [wave, F, board, phase, crossing, swap]
  | more n i j => rw [recurrence, i, j, Hplus, F.eq_3 _ (n+1), F.eq_3 (emit (!p) u) n]; ac_rfl

def total (p : Bool) (u : Grid) : Nat → Grid
| 0 => Z
| n+1 => total p u n ⊞ wave p u n

theorem totalSolution (p : Bool) (u : Grid) (n : Nat) :
    total p u n = A n (emit p u) ⊞ (A n (emit (!p) u) ⊞ F n (emit (!p) u)) := by
  induction n with
  | zero => simp [total, A, F]
  | succ n i => rw [total, i, solution, A, A, cancel', swap (F (n+1) (emit p u)), ← assoc, ← assoc, cancel']; ac_rfl

theorem reconstruct (p : Bool) (u : Grid) (n : Nat) :
    board p u n = u ⊞ spread (total p u n) := by
  induction n with
  | zero => change u = u ⊞ Z; simp
  | succ n i =>
    rw [total, spreadPlus, ← assoc, ← i]
    rfl

/-! ## doubling, with squares interpreted as operator composition -/
def Additive (g : Grid → Grid) := ∀ u v, g (u ⊞ v) = g u ⊞ g v
theorem Additive.z {g} (a : Additive g) : g Z = Z := by simpa using a Z Z

theorem Fadd (n : Nat) : Additive (F n) := by
  intro u v
  induction n using twoStep with
  | zero => simp [F]
  | one => rfl
  | more n i j => rw [F, i, j, Hplus, F.eq_3 _ n, F.eq_3 _ n]; ac_rfl

theorem Aadd (n : Nat) : Additive (A n) := by
  intro u v
  induction n with
  | zero => simp [A]
  | succ n i => rw [A, i, Fadd (n+1), A, A]; ac_rfl

theorem Fcomm {g} (a : Additive g) (c : ∀ u, g (H u) = H (g u)) (n : Nat) (u : Grid) :
    g (F n u) = F n (g u) := by
  induction n using twoStep with
  | zero => exact a.z
  | one => rfl
  | more n i j => rw [F, a, c, i, j, F.eq_3 _ n]

theorem FH (n : Nat) (u : Grid) : F n (H u) = H (F n u) :=
  (Fcomm Hplus (fun _ => rfl) n u).symm

theorem AH (n : Nat) (u : Grid) : A n (H u) = H (A n u) := by
  induction n with
  | zero => rfl
  | succ n i => rw [A, i, FH, A, Hplus]

theorem Fsq (n : Nat) (u : Grid) :
    F (n+2) (F (n+2) u) = H (H (F (n+1) (F (n+1) u))) ⊞ F n (F n u) := by
  rw [F, F.eq_3 _ n, Fadd (n+1), Fadd n, Hplus, FH, FH,
    Fcomm (Fadd n) (FH n) (n+1)]
  rw [assoc, ← assoc (H (F (n+1) (F n u))), zz, lz]

theorem Asq (n : Nat) (u : Grid) :
    A (n+1) (A (n+1) u) = A n (A n u) ⊞ F (n+1) (F (n+1) u) := by
  rw [A, A.eq_2 _ n, Aadd n, Fadd (n+1), Fcomm (Aadd n) (AH n) (n+1)]
  rw [assoc, ← assoc (F (n+1) (A n u)), zz, lz]
theorem doubleF (n : Nat) (u : Grid) :
    F (2*n) u = H (F n (F n u)) ∧
    F (2*n+1) u = F n (F n u) ⊞ F (n+1) (F (n+1) u) := by
  induction n with
  | zero => simp [F]
  | succ n i =>
    rw [Nat.mul_succ]
    have e : F (2*n+2) u = H (F (n+1) (F (n+1) u)) := by
      rw [F.eq_3 _ (2*n), i.1, i.2, Hplus, cancel]
    refine ⟨e, ?_⟩
    rw [F.eq_3 _ (2*n+1), e, i.2, Fsq n]
    ac_rfl

theorem doubleA (n : Nat) (u : Grid) :
    A (2*n) u = H (A n (A n u)) ⊞ F n (F n u) ∧
    A (2*n+1) u = H (A n (A n u)) ⊞ F (n+1) (F (n+1) u) := by
  induction n with
  | zero => simp [A,F]
  | succ n i =>
    have e : A (2*(n+1)) u = H (A (n+1) (A (n+1) u)) ⊞ F (n+1) (F (n+1) u) := by
      rw [Asq n, Hplus, Nat.mul_succ, A.eq_2 _ (2*n+1), i.2, show 2*n+1+1 = 2*(n+1) by omega,
        (doubleF (n+1) u).1]
      ac_rfl
    refine ⟨e, ?_⟩
    rw [A.eq_2 _ (2*(n+1)), e, (doubleF (n+1) u).2, ← assoc, cancel']

/-! ## expansion to a doubled lattice -/
def up (u : Grid) : Grid := fun x y =>
  if x%2 = 0 ∧ y%2 = 0 then u (x/2) (y/2) else false

theorem upAdd : Additive up := by
  intro u v; funext x y; simp only [up, plus]; split <;> rfl

theorem XY (a b : Int) (u : Grid) : X a (Y b u) = Y b (X a u) := by
  funext x y; simp only [X, Y]; ac_rfl

theorem XX (a : Int) (u : Grid) : X a (X a u) = X (a+a) u := by
  funext x y; simp [X, Int.add_assoc, Int.sub_sub]

theorem YY (a : Int) (u : Grid) : Y a (Y a u) = Y (a+a) u := by
  funext x y; simp [Y, Int.add_assoc, Int.sub_sub]

theorem Hup (u : Grid) : H (H (up u)) = up (H u) := by
  unfold H
  rw [← XY, XX, YY]
  funext x y
  have aux (z : Int) : (z+(1+1))%2=z%2 ∧ (z-(1+1))%2=z%2 ∧
      (z+(1+1))/2=z/2+1 ∧ (z-(1+1))/2=z/2-1 := by omega
  simp only [X, Y, up, (aux x).1, (aux x).2.1, (aux x).2.2.1, (aux x).2.2.2,
    (aux y).1, (aux y).2.1, (aux y).2.2.1, (aux y).2.2.2]
  split <;> rfl

theorem upF (n : Nat) (u : Grid) : F n (F n (up u)) = up (F n u) := by
  induction n using twoStep with
  | zero => exact upAdd.z.symm
  | one => rfl
  | more n i j => rw [Fsq n, i, j, Hup, ← upAdd, F.eq_3 u n]

theorem upA (n : Nat) (u : Grid) : A n (A n (up u)) = up (A n u) := by
  induction n with
  | zero => exact upAdd.z.symm
  | succ n i => rw [Asq n, i, upF, ← upAdd, A.eq_2 u n]
/-! ## period on dyadic tori -/
def Periodic (N : Int) (u : Grid) : Prop :=
  (∀ x y, u (x+N) y = u x y) ∧ (∀ x y, u x (y+N) = u x y)

theorem periodic_iff (d : Int) (u : Grid) :
    Periodic (d+d) u ↔ X d u = Z ∧ Y d u = Z := by
  constructor
  · intro h
    constructor
    · funext x y
      have a := h.1 (x-d) y
      rw [show x-d+(d+d) = x+d by omega] at a
      simp [X, Z, a]
    · funext x y
      have a := h.2 x (y-d)
      rw [show y-d+(d+d) = y+d by omega] at a
      simp [Y, Z, a]
  · intro h
    constructor
    · intro x y
      have a := congrFun (congrFun h.1 (x+d)) y
      simpa [X, Z, Int.add_assoc] using a
    · intro x y
      have a := congrFun (congrFun h.2 x) (y+d)
      simpa [Y, Z, Int.add_assoc] using a

theorem dyadicF (k : Nat) (u : Grid) :
    F (2^(k+1)) u = H (F (2^k) (F (2^k) u)) := by
  rw [Nat.pow_succ, Nat.mul_comm]; exact (doubleF _ _).1

theorem twice (d : Int) : d*2 = d+d := by omega

theorem dyadicStep (k : Nat) (u : Grid) :
    H (F (2^k) u) = X (2^k) (Y (2^k) u) := by
  induction k generalizing u with
  | zero => rfl
  | succ k i =>
    rw [dyadicF, ← FH, i, i, ← XY, XX, YY, Int.pow_succ, twice]

theorem halve (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    Periodic 2 (F (2^k) u) := by
  induction k generalizing u with
  | zero => exact h
  | succ k i =>
    rw [dyadicF, ← FH, dyadicStep]
    apply i
    rw [Int.pow_succ, twice, periodic_iff]
    rw [Int.pow_succ, twice, periodic_iff] at h
    constructor
    · rw [XX, XY, ← twice, ← Int.pow_succ, h.1]; rfl
    · rw [← XY, YY, ← twice, ← Int.pow_succ, h.2]; rfl

theorem vanish (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    H (F (2^k) u) = Z := by
  rw [Int.pow_succ, twice, periodic_iff] at h
  rw [dyadicStep, h.2]
  rfl

theorem dyadicA (k : Nat) (u : Grid) (h : H (F (2^k) u) = Z) :
    A (2^(k+1)) u = F (2^k) u := by
  induction k generalizing u with
  | zero =>
    change H u = Z at h
    change A 2 u = u
    simp [A, F, h]
  | succ k i =>
    let m := 2^k
    let n := 2^(k+1)
    have aux : H (F m (H (F m u))) = Z := by rw [FH, ← dyadicF]; exact h
    have hz : H (F m (H (A n u))) = Z := by
      rw [FH, ← Fcomm (Aadd n) (AH n), ← AH, i _ aux, aux]
    have fz : F n (F n u) = Z := by
      rw [dyadicF k (F n u), ← FH, ← FH, h, (Fadd _).z, (Fadd _).z]
    rw [Nat.pow_succ, Nat.mul_comm, (doubleA n u).1, fz, rz, ← AH, i _ hz,
      ← AH, ← Fcomm (Aadd n) (AH n), FH, i _ aux, FH, ← dyadicF]
theorem Fvanish (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    F (2^(k+1)) u = Z := by
  rw [dyadicF, ← FH, vanish k u h, (Fadd _).z]

def sx (u : Grid) : Grid := fun x y => u (x+1) y
def sy (u : Grid) : Grid := fun x y => u x (y+1)
def checker (p : Bool) (u : Grid) : Grid := fun x y =>
  if (odd x ^^ odd y) = p then u x y else false

theorem emitPair (p : Bool) (u : Grid) :
    emit p u ⊞ emit (!p) u =
    (checker false u ⊞ sx (sy (checker false u))) ⊞
    (sx (checker true u) ⊞ sy (checker true u)) := by
  funext x y
  simp only [plus, emit, tile, checker, sx, sy, odd_succ]
  cases p <;> cases odd x <;> cases odd y <;> simp <;> ac_rfl

theorem checkerPeriodic (p : Bool) (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    Periodic (2^(k+1)) (checker p u) := by
  have a (x : Int) : odd (x+2^(k+1)) = odd x := by
    simp only [odd, Int.pow_succ]; congr 1; omega
  constructor
  · intro x y; simp [checker, a, h.1]
  · intro x y; simp [checker, a, h.2]

theorem sxA (n : Nat) (u : Grid) : A n (sx u) = sx (A n u) := by
  have c (v : Grid) : sx (H v) = H (sx v) := by
    funext x y; simp [H, X, Y, sx]
  induction n with
  | zero => rfl
  | succ n i => rw [A, i, ← Fcomm (g := sx) (fun _ _ => rfl) c, A]; rfl

theorem syA (n : Nat) (u : Grid) : A n (sy u) = sy (A n u) := by
  have c (v : Grid) : sy (H v) = H (sy v) := by
    funext x y; simp [H, X, Y, sy]
  induction n with
  | zero => rfl
  | succ n i => rw [A, i, ← Fcomm (g := sy) (fun _ _ => rfl) c, A]; rfl

theorem sxSpread (u : Grid) : spread (sx u) = sx (spread u) := by
  funext x y; simp [spread, sx]
theorem sySpread (u : Grid) : spread (sy u) = sy (spread u) := by
  funext x y; simp [spread, sy]

theorem afterSpread (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    sx (spread (A (2^(k+1)) u)) = spread (A (2^(k+1)) u) ∧
    sy (spread (A (2^(k+1)) u)) = spread (A (2^(k+1)) u) := by
  rw [dyadicA k u (vanish k u h)]
  have r := halve k u h
  have a (x y : Int) : F (2^k) u (x+1) y = F (2^k) u (x-1) y := by
    simpa [show x-1+2=x+1 by omega] using r.1 (x-1) y
  have b (x y : Int) : F (2^k) u x (y+1) = F (2^k) u x (y-1) := by
    simpa [show y-1+2=y+1 by omega] using r.2 x (y-1)
  constructor
  · funext x y; simp [spread, sx, a]; ac_rfl
  · funext x y; simp [spread, sy, b]; ac_rfl

theorem emitPeriodic (p : Bool) (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    Periodic (2^(k+1)) (emit p u) := by
  have a (x : Int) : odd (x+2^(k+1)) = odd x := by
    simp only [odd, Int.pow_succ]; congr 1; omega
  have b (x : Int) : x+2^(k+1)+1 = x+1+2^(k+1) := by omega
  constructor
  · intro x y; simp [emit, tile, a, b, h.1]
  · intro x y; simp [emit, tile, a, b, h.2]

/-- this gives a return time. some boards return sooner. -/
theorem period (p : Bool) (k : Nat) (u : Grid) (h : Periodic (2^(k+1)) u) :
    board p u (2^(k+1)) = u := by
  have e := afterSpread k _ (checkerPeriodic false k u h)
  have o := afterSpread k _ (checkerPeriodic true k u h)
  rw [reconstruct, totalSolution, Fvanish k _ (emitPeriodic _ k u h), rz,
    ← Aadd _, emitPair]
  simp only [Aadd _ _ _, sxA, syA, spreadPlus, sxSpread, sySpread, e.1, e.2, o.1, o.2, zz, rz]
/-! ## the six cases for the local refinement table -/

def delta (N : Int) : Grid := fun x y => decide (x % N = 0 ∧ y % N = 0)

theorem even_mod (x N : Int) : x % (2*N) = 0 → x % 2 = 0 := by
  intro h
  rw [← Int.emod_emod_of_dvd x (Int.dvd_mul_right 2 N), h]
  rfl

theorem deltaUp (N : Int) : delta (2*N) = up (delta N) := by
  have aux (x : Int) : x%(2*N) = 0 ↔ x%2 = 0 ∧ (x/2)%N = 0 := by
    by_cases h : x%2=0
    · have z : x%(2*N) = 2*((x/2)%N) := by
        rw [← Int.mul_emod_mul_of_pos _ _ (by decide : (0:Int)<2)]
        congr 1
        omega
      omega
    · exact iff_of_false (fun e => h (even_mod x N e)) (fun e => h e.1)
  funext x y
  simp only [delta, up, aux]
  split <;> simp_all <;> grind

theorem upValue (u : Grid) (x y : Int) :
    up u x y = if odd x = false ∧ odd y = false then u (x/2) (y/2) else false := by
  have even (a : Int) : odd a = false ↔ a%2 = 0 := by simp [odd]; omega
  simp only [up, even]

theorem HupValue (u : Grid) (x y : Int) :
    H (up u) x y = if odd x = true ∧ odd y = true then tile u (x/2) (y/2) else false := by
  have aux (z : Int) (o : odd z = true) : (z+1)/2=z/2+1 ∧ (z-1)/2=z/2 := by
    simp [odd] at o; omega
  simp only [H, X, Y, upValue, odd_succ, odd_pred]
  cases a : odd x <;> cases b : odd y <;> simp
  rw [(aux x a).1, (aux x a).2, (aux y b).1, (aux y b).2]
  unfold tile
  ac_rfl

abbrev Triple := Bool × Bool × Bool
def triple (N : Int) (t : Nat) (x y : Int) : Triple :=
  (A t (delta N) x y, F t (delta N) x y, F (t+1) (delta N) x y)

def children (N : Int) (t : Nat) (x y : Int) : Triple × Triple :=
  let i := x/2
  let j := y/2
  if odd x = false ∧ odd y = false then
    let f := F t (delta N) i j
    let g := F (t+1) (delta N) i j
    ((f, false, f ^^ g), (g, f ^^ g, false))
  else if odd x = true ∧ odd y = true then
    let a := tile (A t (delta N)) i j
    let f := tile (F t (delta N)) i j
    let g := tile (F (t+1) (delta N)) i j
    ((a, f, false), (a, false, g))
  else ((false, false, false), (false, false, false))

theorem initial (x y : Int) : triple 1 0 x y = (false, false, true) := by
  simp [triple, A, F, delta, Z]

theorem childTable (N : Int) (t : Nat) (x y : Int) :
    (triple (2*N) (2*t) x y, triple (2*N) (2*t+1) x y) = children N t x y := by
  unfold triple
  rw [deltaUp, (doubleA t _).1, (doubleA t _).2, (doubleF t _).1, (doubleF t _).2,
    show 2*t+1+1 = 2*(t+1) by omega, (doubleF (t+1) _).1]
  simp only [upA, upF, plus, HupValue, upValue, children]
  cases odd x <;> cases odd y <;> simp

/-! ## response to a translated single-cell input -/

def move (s r : Int) (u : Grid) : Grid := fun x y => u (x-s) (y-r)

theorem moveH (s r : Int) (u : Grid) : move s r (H u) = H (move s r u) := by
  funext x y
  have a (z d : Int) : z-d+1 = z+1-d := by omega
  have b (z d : Int) : z-d-1 = z-1-d := by omega
  simp only [move, H, X, Y, a x s, a y r, b x s, b y r]

theorem moveF (s r : Int) (n : Nat) (u : Grid) : F n (move s r u) = move s r (F n u) :=
  (Fcomm (fun _ _ => rfl) (moveH s r) n u).symm

theorem moveA (s r : Int) (n : Nat) (u : Grid) : A n (move s r u) = move s r (A n u) := by
  induction n with
  | zero => rfl
  | succ n i => rw [A, i, moveF, A]; rfl

def corner (p : Bool) (s : Int) : Int := if odd s = p then 0 else 1

theorem cornerOther (p : Bool) (s : Int) : corner (!p) s = 1 - corner p s := by
  unfold corner
  cases p <;> cases odd s <;> decide

def mark (N s x : Int) : Bool := decide ((x-s)%N = 0)

theorem markOdd (N s x : Int) (h : odd x ≠ odd s) : mark (2*N) s x = false := by
  simp only [mark, decide_eq_false_iff_not]
  intro a
  have e := even_mod _ _ a
  apply h
  simp only [odd]
  congr 1
  omega

theorem oneAxis (p : Bool) (N s x : Int) :
    (if odd x = p then mark (2*N) s x ^^ mark (2*N) s (x+1) else false) =
    mark (2*N) (s-corner p s) x := by
  have m : mark (2*N) (s-1) x = mark (2*N) s (x+1) := by
    simp [mark, show x-(s-1) = x+1-s by omega]
  have a := markOdd N s x
  have b := markOdd N s (x+1)
  rw [odd_succ] at b
  unfold corner
  cases p <;> cases ex : odd x <;> cases es : odd s <;> simp_all

theorem emitSingle (p : Bool) (N s r : Int) :
    emit p (move s r (delta (2*N))) =
    move (s-corner p s) (r-corner p r) (delta (2*N)) := by
  have fact (a b c d : Bool) :
      (((a && c) ^^ (b && c)) ^^ ((a && d) ^^ (b && d))) = ((a ^^ b) && (c ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have elem (x y s r : Int) : move s r (delta (2*N)) x y =
      (mark (2*N) s x && mark (2*N) r y) := by simp [move, delta, mark]
  funext x y
  simp only [emit, tile, elem, fact]
  rw [← oneAxis p N s x, ← oneAxis p N r y]
  by_cases a : odd x = p <;> by_cases b : odd y = p <;> simp [a,b]

theorem impulse (p : Bool) (N s r : Int) (t : Nat) :
    board p (move s r (delta (2*N))) t =
    move s r (delta (2*N)) ⊞ spread
      (move (s-corner p s) (r-corner p r) (A t (delta (2*N))) ⊞
       move (s-(1-corner p s)) (r-(1-corner p r)) (A t (delta (2*N)) ⊞ F t (delta (2*N)))) := by
  rw [reconstruct, totalSolution, emitSingle, emitSingle, moveA, moveA, moveF,
    cornerOther, cornerOther]
  rfl
theorem linear (p : Bool) (u v : Grid) (n : Nat) :
    board p (u ⊞ v) n = board p u n ⊞ board p v n := by
  induction n with
  | zero => rfl
  | succ n i =>
    simp only [board, i, tick, emitPlus, spreadPlus]
    ac_rfl

theorem spreadMove (u : Grid) (x y i j a b : Int) :
    spread (move (-x-1-i) (-y-1-j) u) a b = tile u (x+a+i) (y+b+j) := by
  have aux (x i a : Int) : a-(-x-1-i)=x+a+i+1 ∧ a-1-(-x-1-i)=x+a+i := by omega
  simp only [spread, move, tile, (aux x i a).1, (aux x i a).2, (aux y j b).1,
    (aux y j b).2]
  ac_rfl

theorem cornerBit (x t : Int) : corner (odd t) (-x-1) = (1+x+t)%2 := by
  unfold corner
  have h (u : Int) : odd u = true ↔ u%2 = 1 := by simp [odd]
  have z (u : Int) : odd u = false ↔ u%2 = 0 := by simp [odd]; omega
  cases ht : odd t
  · simp only [z] at *; split <;> omega
  · simp only [h] at *; split <;> omega

theorem phaseParity (p : Bool) (n : Nat) : phase p n = (p ^^ odd n) := by
  induction n with
  | zero => simp [phase, odd]
  | succ n i => simp [phase, i, odd_succ]

theorem finalOdd (n : Nat) : phase (odd (n+1 : Nat)) n = true := by
  rw [phaseParity]
  simp [odd_succ]

/-- coordinates a,b give the target pixel. the reflected source has coordinates x,y.
    the hypothesis excludes the pixel at the edited site, including periodic copies. -/
theorem pixel (N x y a b : Int) (t : Nat) (u : Grid)
    (outside : move (-x-1) (-y-1) (delta (2*N)) a b = false) :
    let i := (1+x+t)%2
    let j := (1+y+t)%2
    let v := move (-x-1) (-y-1) (delta (2*N))
    let f := A t (delta (2*N))
    let g := F t (delta (2*N))
    (board (odd t) (u ⊞ v) t a b ^^ board (odd t) u t a b) =
      (tile f (x+a+i) (y+b+j) ^^ tile (f ⊞ g) (x+a+(1-i)) (y+b+(1-j))) := by
  dsimp only
  rw [linear, impulse, spreadPlus, cornerBit, cornerBit]
  simp only [plus, outside, spreadMove]
  have xor (a b : Bool) : ((a ^^ (false ^^ b)) ^^ a) = b := by cases a <;> cases b <;> rfl
  exact xor _ _

end OneBit.Wave
