import Std

/-!
# direct finite census

a torus is a single natural number. each site holds a 16-bit word of
effects on the readout. site 0 occupies the least significant word.
within each word the readout runs from the most significant bit in
row-major order. sets of 16-bit effects use a different packing, one
bit at position x for effect x. all theorem computations use the kernel.
the final scalar replay is an executable regression test.
-/
namespace OneBit.Physical

def ones (n : Nat) : Nat := (1 <<< n) - 1

/-- a one every stride bits, repeated n times. -/
def rep (n stride : Nat) : Nat := ones (n * stride) / ones stride

/-- a central s by s square of enabled cells. -/
def square (n s : Nat) : Nat :=
  (ones (s*16) * rep s (n*16)) <<< (16*((n-s)/2)*(n+1))

/-- moving right adds 16−1 to the bit position. moving down adds 16n−4. -/
def seed (n : Nat) : Nat :=
  let row := ((1 <<< 15) + (1 <<< 30) + (1 <<< 45) + (1 <<< 60))
  (row * rep 4 (16*n - 4)) <<< (16*(n/2-2)*(n+1))

/-- swap each pair of s-bit neighbours inside each block. odd phase
exchanges the first and last entries across the periodic seam. -/
def swap (w block s phase x : Nat) : Nat :=
  let low := rep (w / (2*s)) (2*s) * ones s
  if phase = 0 then
    ((x &&& low) <<< s) ||| ((x >>> s) &&& low)
  else
    let first := rep (w / block) block * ones s
    let inside := low - first
    ((x &&& inside) >>> s) ||| ((x <<< s) &&& inside) |||
      ((x &&& first) <<< (block-s)) ||| ((x >>> (block-s)) &&& first)

/-- H(v) xor V(v xor H(v)), the other three sites of each tile. -/
def step (n phase v : Nat) : Nat :=
  let h := swap (16*n*n) (16*n) 16 phase v
  h ^^^ swap (16*n*n) (16*n*n) (16*n) phase (v ^^^ h)

/-- split 2^d words in half. an empty enabled region contributes
nothing. an enabled region of zero values contributes the effect 0. -/
def image : Nat → Nat → Nat → Nat
  | 0, m, v => if m == 0 then 0 else 1 <<< v
  | k+1, m, v =>
    if m == 0 then 0 else if v == 0 then 1 else
    let b := 16 <<< k
    image k (m &&& ones b) (v &&& ones b) ||| image k (m >>> b) (v >>> b)

/-- count layers backwards from the deadline. the first uses phase 1. -/
def pull (n : Nat) : Nat → Nat
  | 0 => seed n
  | k+1 => step n ((k+1)%2) (pull n k)

def census (n d m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => image d m (pull n (k+1) &&& m) ||| census n d m k

def distant (logn : Nat) : Nat :=
  let n := 1 <<< logn
  census n (2*logn) (ones (16*n*n) - square n (n/2)) n

/-- count the set bits among the first 2^k positions. -/
def count : Nat → Nat → Nat
  | 0, u => if u.testBit 0 then 1 else 0
  | k+1, u => if u == 0 then 0 else
      count k (u &&& ones (1 <<< k)) + count k (u >>> (1 <<< k))

def exterior (logn : Nat) : Nat :=
  let n := 1 <<< logn
  census n (2*logn) (ones (16*n*n) - square n 4) n

def members (v : Nat) : List Nat :=
  (List.range 65536).filter fun i => v.testBit i

/-- the bit at index x is set when bit k of x is clear. -/
def stripe (k : Nat) : Nat :=
  let s := 1 <<< k
  rep (65536 / (2*s)) (2*s) * ones s

/-- the upper half of the first set contributes sums with bit k toggled. -/
def pairs : Nat → Nat → Nat → Nat
  | 0, a, b => if a.testBit 0 then b else 0
  | k+1, a, b =>
    if a == 0 then 0 else
    let s := 1 <<< k
    let v := pairs k (a >>> s) b
    let low := stripe k
    pairs k (a &&& ones s) b ||| (((v &&& low) <<< s) ||| ((v >>> s) &&& low))

def forbidden (a b c d : Nat) : Nat :=
  stripe a ^^^ stripe b ^^^ stripe c ^^^ stripe d

def allowed : Nat :=
  ones 65536 ^^^ (forbidden 14 13 10 9 ||| forbidden 6 5 2 1 |||
    forbidden 11 10 7 6 ||| forbidden 9 8 5 4)

private theorem stripe_rec : ∀ k : Fin 16,
    (stripe k ^^^ (stripe k <<< (2 ^ (k : Nat)))) &&& ones 65536 = ones 65536 := by
  decide +kernel

@[simp] theorem ones_bit (n i : Nat) : (ones n).testBit i = decide (i < n) := by
  simp only [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem stripe_bit (k : Nat) (hk : k < 16) (i : Nat) (hi : i < 65536) :
    (stripe k).testBit i = !i.testBit k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have e := congrArg (fun a => Nat.testBit a i) (stripe_rec ⟨k,hk⟩)
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, ones_bit,
      decide_eq_true hi, Bool.and_true] at e
    have pos := Nat.two_pow_pos k
    by_cases h : i < 2^k
    · simp [show ¬ i ≥ 2^k by omega] at e
      simp [Nat.testBit_lt_two_pow h, e]
    · have ih' := ih (i - 2^k) (by omega) (by omega)
      have l : i / 2^k = (i - 2^k) / 2^k + 1 := by
        have s := Nat.add_div_right (i - 2^k) pos
        rwa [Nat.sub_add_cancel (by omega : 2^k ≤ i)] at s
      have alt : i.testBit k = !((i - 2^k).testBit k) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, l]
        rw [Bool.eq_iff_iff]
        simp
        omega
      simp only [decide_eq_true (show i ≥ 2^k by omega), Bool.true_and, ih'] at e
      rw [alt]
      revert e
      cases (stripe k).testBit i <;> cases (i - 2^k).testBit k <;> decide

def parity (x a b c d : Nat) : Bool :=
  x.testBit a ^^ x.testBit b ^^ x.testBit c ^^ x.testBit d

def admissible (x : Nat) : Bool :=
  !(parity x 14 13 10 9 || parity x 6 5 2 1 || parity x 11 10 7 6 || parity x 9 8 5 4)

private theorem flip_parity : ∀ a b c d : Bool,
    (!a ^^ !b ^^ !c ^^ !d) = (a ^^ b ^^ c ^^ d) := by decide

theorem allowed_spec (x : Nat) (hx : x < 65536) :
    allowed.testBit x = admissible x := by
  simp only [admissible, parity, allowed, forbidden, Nat.testBit_xor, Nat.testBit_or,
    ones_bit, decide_eq_true hx, Bool.true_xor]
  simp (disch := first | assumption | decide) only [stripe_bit, flip_parity]

private theorem toggle_clear {x k : Nat} (h : x.testBit k = false) :
    x ^^^ 2^k = 2^k + x := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h
    have m := Nat.xor_mod_two_pow (a := x) (b := 1) (n := 1)
    have d := Nat.xor_div_two (a := x) (b := 1)
    simp only [Nat.pow_one, show x % 2 = 0 by omega, Nat.zero_xor] at m
    simp at d
    rw [Nat.pow_zero]
    omega
  | succ k ih =>
    rw [Nat.testBit_succ] at h
    have m := Nat.xor_mod_two_pow (a := x) (b := 2^(k+1)) (n := 1)
    have d := Nat.xor_div_two (a := x) (b := 2^(k+1))
    rw [Nat.pow_succ] at m d ⊢
    simp at m
    simp [ih h] at d
    omega

private theorem shuffle (k : Nat) (hk : k < 16) (v x : Nat) (hx : x < 65536) :
    (((v &&& stripe k) <<< (1 <<< k)) |||
      ((v >>> (1 <<< k)) &&& stripe k)).testBit x = v.testBit (x ^^^ 2^k) := by
  simp only [Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, stripe_bit k hk x hx]
  rw [stripe_bit k hk (x-2^k) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hx)]
  by_cases h : x.testBit k = false
  · rw [h, toggle_clear h]
    by_cases g : x < 2^k
    · simp [show ¬ x ≥ 2^k by omega]
    · have e := Nat.testBit_two_pow_add_eq (x-2^k) k
      rw [Nat.add_sub_of_le (by omega : 2^k ≤ x), h] at e
      simp [show (x-2^k).testBit k = true by simpa using e.symm]
  · have hg : 2^k ≤ x := by
      exact Nat.le_of_not_gt (fun g => h (Nat.testBit_lt_two_pow g))
    have e := Nat.testBit_two_pow_add_eq (x-2^k) k
    rw [Nat.add_sub_of_le hg] at e
    have g : (x-2^k).testBit k = false := by
      rw [e] at h
      simpa using h
    have u := toggle_clear g
    rw [Nat.add_sub_of_le hg] at u
    have u' := congrArg (· ^^^ 2^k) u
    simp [Nat.xor_assoc] at u'
    simp [show x.testBit k = true by simpa using h, g, hg, u'.symm]

theorem pairs_spec (k : Nat) (hk : k ≤ 16) (a b x : Nat) (hx : x < 65536) :
    (pairs k a b).testBit x = true ↔
    ∃ y < 2^k, a.testBit y = true ∧ b.testBit (x ^^^ y) = true := by
  induction k generalizing a x with
  | zero =>
    simp only [pairs, Nat.pow_zero, Nat.lt_one_iff]
    cases h : a.testBit 0 <;> simp [h]
  | succ k ih =>
    have h : k < 16 := hk
    have hp : 2^k < 65536 := Nat.pow_lt_pow_right (a := 2) (by decide) h
    have hu : x ^^^ 2^k < 65536 := Nat.xor_lt_two_pow (n := 16) hx hp
    by_cases ha : a = 0
    · simp [pairs, ha]
    simp only [pairs, show (a == 0) = false by simpa using ha, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.testBit_or, shuffle k h _ x hx, Bool.or_eq_true, ih (by omega) _ _ hx,
      ih (by omega) _ _ hu, Nat.pow_succ]
    simp only [Nat.one_shiftLeft, Nat.testBit_and, ones_bit, Nat.testBit_shiftRight,
      Bool.and_eq_true, decide_eq_true_eq, Nat.xor_assoc]
    constructor
    · rintro (⟨y, hy, ⟨hy', _⟩, hb⟩ | ⟨y, hy, hy', hb⟩)
      · exact ⟨y, by omega, hy', hb⟩
      · have e := toggle_clear (Nat.testBit_lt_two_pow hy)
        rw [Nat.xor_comm] at e
        rw [e] at hb
        exact ⟨2^k + y, by omega, hy', hb⟩
    · rintro ⟨y, hy, hy', hb⟩
      by_cases hsmall : y < 2^k
      · exact .inl ⟨y, hsmall, ⟨hy', hsmall⟩, hb⟩
      · right
        have g : y - 2^k < 2^k := by omega
        have e := toggle_clear (Nat.testBit_lt_two_pow g)
        rw [Nat.xor_comm, Nat.add_sub_of_le (by omega : 2^k ≤ y)] at e
        refine ⟨y - 2^k, g, ?_, ?_⟩
        · rwa [Nat.add_sub_of_le (by omega : 2^k ≤ y)]
        · rwa [e]

theorem count_spec (k u : Nat) :
    count k u = ((List.range (2^k)).filter u.testBit).length := by
  induction k generalizing u with
  | zero =>
    change (if u.testBit 0 then 1 else 0) = ([0].filter u.testBit).length
    cases h : u.testBit 0 <;> simp [h]
  | succ k ih =>
    by_cases hu : u = 0
    · subst u
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]
      simp [count]
    simp only [count, show (u == 0) = false by simpa using hu, Bool.false_eq_true, ↓reduceIte,
      Nat.one_shiftLeft, Nat.pow_succ, Nat.mul_two, List.range_add, List.filter_append,
      List.length_append, List.filter_map, List.length_map, ih]
    congr 1
    · congr 1
      apply List.filter_congr
      intro x hx
      simp [Nat.testBit_and, List.mem_range.mp hx]
    · congr 1
      apply List.filter_congr
      intro x _
      exact Nat.testBit_shiftRight u

/-- the block matrix is self-adjoint for the mod-2 dot product. -/
theorem block_transpose : ∀ a b c d u v w z : Bool,
    (((b ^^ c ^^ d) && u) ^^ ((a ^^ c ^^ d) && v) ^^
      ((a ^^ b ^^ d) && w) ^^ ((a ^^ b ^^ c) && z)) =
    ((a && (v ^^ w ^^ z)) ^^ (b && (u ^^ w ^^ z)) ^^
      (c && (u ^^ v ^^ z)) ^^ (d && (u ^^ v ^^ w))) := by decide +kernel

theorem rolls : pull 8 8 = seed 8 ∧ pull 16 16 = seed 16 ∧
    pull 32 32 = seed 32 ∧ pull 64 64 = seed 64 := by decide +kernel

theorem periodic (n : Nat) (even : n%2 = 0) (base : pull n n = seed n) (t : Nat) :
    pull n (n+t) = pull n t := by
  induction t with
  | zero => exact base
  | succ t ih =>
    rw [← Nat.add_assoc, pull, pull, ih,
        show (n+t+1)%2 = (t+1)%2 by omega]

theorem periodic64 (t : Nat) : pull 64 (64+t) = pull 64 t :=
  periodic 64 (by decide) rolls.2.2.2 t

private theorem parity_xor (x y a b c d : Nat) :
    parity (x ^^^ y) a b c d = (parity x a b c d ^^ parity y a b c d) := by
  simp only [parity, Nat.testBit_xor]
  exact (by decide : ∀ m n o p q r s t : Bool,
    ((m ^^ q) ^^ (n ^^ r) ^^ (o ^^ s) ^^ (p ^^ t)) =
    ((m ^^ n ^^ o ^^ p) ^^ (q ^^ r ^^ s ^^ t))) _ _ _ _ _ _ _ _

theorem xor_closed (x y : Nat) (hx : admissible x) (hy : admissible y) :
    admissible (x ^^^ y) := by
  simp [admissible] at hx hy
  simp [admissible, parity_xor, hx, hy]

theorem one_tick :
    (pull 8 1 >>> (16 * (8 + 1))) &&& 65535 = 32768 ∧
    (step 8 0 (seed 8) >>> (16 * (8 + 1))) &&& 65535 = 0 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem smaller :
    count 16 (distant 3) = 129 ∧ count 16 (exterior 3) = 129 ∧
    count 16 (distant 4) = 441 ∧ count 16 (exterior 4) = 607 ∧
    count 16 (distant 5) = 1011 ∧ count 16 (exterior 5) = 1027 := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem census64 :
    count 16 (distant 6) = 1147 ∧ distant 6 = exterior 6 ∧
    (distant 6).testBit 0 = true ∧ (distant 6).testBit 65535 = false ∧
    pairs 16 (distant 6) (distant 6) = allowed ∧ count 16 allowed = 4096 := by
  decide +kernel

theorem two_edits (x : Nat) (hx : x < 65536) :
    admissible x = true ↔ ∃ y < 65536,
    (distant 6).testBit y = true ∧ (distant 6).testBit (x ^^^ y) = true := by
  rw [← allowed_spec x hx, ← census64.2.2.2.2.1]
  exact pairs_spec 16 (by decide) _ _ x hx

theorem cardinalities :
    (members (distant 6)).length = 1147 ∧ (members (exterior 6)).length = 1147 ∧
    (members allowed).length = 4096 := by
  have C (u : Nat) : (members u).length = count 16 u := (count_spec 16 u).symm
  rw [← census64.2.1, C, C]
  exact ⟨census64.1, census64.1, census64.2.2.2.2.2⟩

/-- four 2-bit labels encode the images of 0, 1, 2, 3 in that order. -/
def isPerm (x : Nat) : Bool :=
  let a := x &&& 3
  let b := (x >>> 2) &&& 3
  let c := (x >>> 4) &&& 3
  let d := (x >>> 6) &&& 3
  a != b && a != c && a != d && b != c && b != d && c != d

def perms : List Nat := (List.range 256).filter isPerm

def apart (p q : Nat) : Bool :=
  let v := p ^^^ q
  v &&& 3 != 0 && v &&& 12 != 0 && v &&& 48 != 0 && v &&& 192 != 0

/-- opposite vertices p and q have c common neighbours. the two other
vertices can each choose any of them, including the same one. -/
def strong : Nat :=
  (perms.map fun p => (perms.map fun q =>
    let c := (perms.filter fun r => apart p r && apart q r).length
    c * c).sum).sum

set_option maxHeartbeats 4000000 in
theorem family_count : perms.length ^ 4 = 331776 ∧ strong = 7704 := by decide +kernel

/-- independent scalar replay. index each tile by its top-left corner
and update its four cells in place using their unmodified xor. -/
def scalar (n w h : Nat) : Std.HashSet Nat := Id.run do
  let x₀ := n / 2 - w / 2
  let y₀ := n / 2 - h / 2
  let mut g := Array.replicate (n*n) 0
  for j in [0:w*h] do
    g := g.set! ((y₀ + j / w)*n + x₀ + j%w) (1 <<< (w*h - 1 - j))
  let mut masks : Std.HashSet Nat := {}
  for t in [1:n+1] do
    for y in [t%2:n:2] do
      for x in [t%2:n:2] do
        let x' := (x+1)%n
        let y' := (y+1)%n
        let a := y*n + x
        let b := y*n + x'
        let c := y'*n + x
        let d := y'*n + x'
        let z := g[a]! ^^^ g[b]! ^^^ g[c]! ^^^ g[d]!
        g := g.set! a (g[a]! ^^^ z)
        g := g.set! b (g[b]! ^^^ z)
        g := g.set! c (g[c]! ^^^ z)
        g := g.set! d (g[d]! ^^^ z)
    for i in [0:n*n] do
      let x := i % n
      let y := i / n
      if x < n/4 || x ≥ 3*n/4 || y < n/4 || y ≥ 3*n/4 then
        masks := masks.insert g[i]!
  return masks

def scalarMatches (k : Nat) : Bool :=
  (scalar (1 <<< k) 4 4).toList.mergeSort == members (distant k)

-- these checks run the lean evaluator and add no proof declarations.
#guard [3,4,5,6].all scalarMatches
#guard ([(4,5),(5,5),(5,6),(6,6),(8,8)].map fun wh => (scalar 64 wh.1 wh.2).size) ==
  [1988, 3238, 4634, 6305, 13589]

end OneBit.Physical
