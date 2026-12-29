import OneBit.Wave
import OneBit.Closure

/-! pointwise interpretation of the packed refinement code. -/
namespace OneBit.Refine
open Wave Closure

def pack (z : Triple) : Nat := z.1.toNat + 2*z.2.1.toNat + 4*z.2.2.toNat

def both (u v : Triple) : Triple :=
  (u.1 ^^ v.1, u.2.1 ^^ v.2.1, u.2.2 ^^ v.2.2)

theorem packXor (a b : Triple) : pack a ^^^ pack b = pack (both a b) := by
  rcases a with ⟨a,b₁,c⟩
  rcases b with ⟨d,e,f⟩
  cases a <;> cases b₁ <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem packEven (a : Triple) :
    let u := pack a
    let f := (u >>> 1) &&& 1
    let g := u >>> 2
    (f + 4 * (f ^^^ g), g + 2 * (f ^^^ g)) =
    (pack (a.2.1, false, a.2.1 ^^ a.2.2), pack (a.2.2, a.2.1 ^^ a.2.2, false)) := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem packOdd (a : Triple) :
    (pack a &&& 3, pack a &&& 5) =
    (pack (a.1, a.2.1, false), pack (a.1, false, a.2.2)) := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem packTile (N x y : Int) (t : Nat) :
    pack (triple N t x y) ^^^ pack (triple N t (x+1) y) ^^^
    pack (triple N t x (y+1)) ^^^ pack (triple N t (x+1) (y+1)) =
    pack (tile (A t (delta N)) x y, tile (F t (delta N)) x y,
      tile (F (t+1) (delta N)) x y) := by
  simp only [packXor, both, triple, tile, Bool.xor_assoc]

def Window (w : Nat) (N x y : Int) (t : Nat) : Prop :=
  ∀ i j : Nat, i < 4 → j < 4 →
    get w (4*j+i) = pack (triple N t (x+i-1) (y+j-1))

theorem refinePair (w : Nat) (N x y : Int) (t i j : Nat)
    (h : Window w N x y t) (hi : i < 7) (hj : j < 7) :
    (refineAt w i j 0, refineAt w i j 1) =
    (pack (triple (2*N) (2*t) (2*x+i-2) (2*y+j-2)),
     pack (triple (2*N) (2*t+1) (2*x+i-2) (2*y+j-2))) := by
  have ct := childTable N t (2*x+i-2) (2*y+j-2)
  rw [show (pack (triple (2*N) (2*t) (2*x+i-2) (2*y+j-2)),
            pack (triple (2*N) (2*t+1) (2*x+i-2) (2*y+j-2))) =
      Prod.map pack pack (children N t (2*x+i-2) (2*y+j-2)) from congrArg (Prod.map pack pack) ct]
  have half (x : Int) (i : Nat) : (2*x+i-2)/2 = x+↑(i/2)-1 := by omega
  have parity (x : Int) (i : Nat) : odd (2*x+i-2) = (i%2 == 1) := by
    apply Bool.eq_iff_iff.mpr; simp [odd]; omega
  have first := h (i/2) (j/2) (by omega) (by omega)
  simp only [refineAt, children, half, parity, first]
  rcases show i%2 = 0 ∨ i%2 = 1 by omega with a|a <;>
    rcases show j%2 = 0 ∨ j%2 = 1 by omega with b|b <;> simp [a,b,Prod.map]
  · simpa [triple] using packEven (triple N t (x+↑(i/2)-1) (y+↑(j/2)-1))
  · rfl
  · rfl
  · have r := h (i/2+1) (j/2) (by omega) (by omega)
    have s := h (i/2) (j/2+1) (by omega) (by omega)
    have u := h (i/2+1) (j/2+1) (by omega) (by omega)
    let l := x+↑(i/2)-1
    let m := y+↑(j/2)-1
    rw [show 4*(j/2)+(i/2+1) = 4*(j/2)+i/2+1 by omega,
      show x+↑(i/2+1)-1 = l+1 by unfold l; omega] at r
    rw [show 4*(j/2+1)+i/2 = 4*(j/2)+i/2+4 by omega,
      show y+↑(j/2+1)-1 = m+1 by unfold m; omega] at s
    rw [show 4*(j/2+1)+(i/2+1) = 4*(j/2)+i/2+5 by omega,
      show x+↑(i/2+1)-1 = l+1 by unfold l; omega,
      show y+↑(j/2+1)-1 = m+1 by unfold m; omega] at u
    simp only [r, s, u, l, m, Int.natCast_ediv, show ((2:Nat):Int) = 2 by rfl]
    rw [packTile]
    simpa [l,m] using packOdd (tile (A t (delta N)) l m, tile (F t (delta N)) l m,
      tile (F (t+1) (delta N)) l m)
theorem refine (w d : Nat) (N x y : Int) (t i j : Nat)
    (h : Window w N x y t) (hd : d < 8) (hi : i < 7) (hj : j < 7) :
    refineAt w i j (d/4) =
    pack (triple (2*N) (2*t+d/4) (2*x+i-2) (2*y+j-2)) := by
  have c := refinePair w N x y t i j h hi hj
  rcases show d/4=0 ∨ d/4=1 by omega with a|a
  · rw [a, Nat.add_zero]; exact (Prod.mk.inj c).1
  · rw [a]; exact (Prod.mk.inj c).2

/-! ## reading a packed list of triples -/
def packed (f : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc ||| (f k <<< (3*k))) 0

theorem hiBit (x r : Nat) (hx : x < 8) (hr : 3 ≤ r) : x.testBit r = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n:=2) (by decide) hr))

theorem bitPacked (f : Nat → Nat) (n k r : Nat) (hr : r < 3)
    (hf : ∀ i, i < n → f i < 8) :
    (packed f n).testBit (3*k+r) = if k < n then (f k).testBit r else false := by
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    have a : packed f (n+1) = packed f n ||| (f n <<< (3*n)) := by
      simp [packed, List.range_succ]
    rw [a, Nat.testBit_or, ih (fun i hi => hf i (by omega)), Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy k n with e|e|e
    · simp [e, show k < n+1 by omega, show ¬ (3*k+r ≥ 3*n) by omega]
    · simp [e]
    · rw [hiBit _ _ (hf n (by omega)) (by omega)]
      simp [show ¬ k < n by omega, show ¬ k < n+1 by omega]

theorem getPacked (f : Nat → Nat) (n k : Nat) (hk : k < n)
    (hf : ∀ i, i < n → f i < 8) : get (packed f n) k = f k := by
  apply Nat.eq_of_testBit_eq
  intro r
  unfold Closure.get
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show 7 = 2^3-1 by rfl,
    Nat.testBit_two_pow_sub_one]
  by_cases a : r < 3
  · simp [a, bitPacked f n k r a hf, hk]
  · simp [a, hiBit _ _ (hf k hk) (by omega : 3 ≤ r)]

theorem packBound (z : Triple) : pack z < 8 := by
  rcases z with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem startWindow (x y : Int) : Window start 1 x y 0 := by
  have s : start = packed (fun _ => 4) 16 := by decide
  intro i j hi hj
  rw [s, getPacked _ _ _ (by omega) (by intros; decide), initial]
  rfl

theorem expandGet (w d width k : Nat) (N x y : Int) (t : Nat)
    (h : Window w N x y t) (hd : d < 8) (hw : width = 2 ∨ width = 4)
    (hk : k < (width+2)*(width+2)) :
    let i := 2 - width/2 + d%2 + k%(width+2)
    let j := 2 - width/2 + d/2%2 + k/(width+2)
    get (expand w d width) k =
      pack (triple (2*N) (2*t+d/4) (2*x+i-2) (2*y+j-2)) := by
  let a := 2 - width/2 + d%2
  let b := 2 - width/2 + d/2%2
  let f (k : Nat) := refineAt w (a+k%(width+2)) (b+k/(width+2)) (d/4)
  have fact (i : Nat) (hi : i < (width+2)*(width+2)) :
      f i = pack (triple (2*N) (2*t+d/4) (2*x+↑(a+i%(width+2))-2) (2*y+↑(b+i/(width+2))-2)) := by
    exact refine w d N x y t _ _ h hd
      (by unfold a; rcases hw with rfl|rfl <;> omega)
      (by unfold b; rcases hw with rfl|rfl <;> omega)
  exact (getPacked f _ k hk (fun i hi => (fact i hi).symm ▸ packBound _)).trans (fact k hk)
theorem expandWindow (w d : Nat) (N x y : Int) (t : Nat) (h : Window w N x y t)
    (hd : d < 8) : Window (expand w d 2) (2*N) (2*x+↑(d%2)) (2*y+↑(d/2%2)) (2*t+d/4) := by
  intro i j hi hj
  rw [expandGet w d 2 _ _ _ _ _ h hd (Or.inl rfl) (by omega)]
  congr 2 <;> omega

theorem expandSix (w d : Nat) (N x y : Int) (t : Nat) (h : Window w N x y t)
    (hd : d < 8) (i j : Nat) (hi : i < 6) (hj : j < 6) :
    get (expand w d 4) (6*j+i) =
      pack (triple (2*N) (2*t+d/4) (2*x+↑(d%2)+i-2) (2*y+↑(d/2%2)+j-2)) := by
  rw [expandGet w d 4 _ _ _ _ _ h hd (Or.inr rfl) (by omega)]
  congr 2 <;> omega

/-! ## the final four-corner sum -/

def low (z e : Nat) := 1 ^^^ z ^^^ e
def dx (d : Nat) := low (d%2) (d/4)
def dy (d : Nat) := low (d/2%2) (d/4)
def mix (a b : Nat) := (a ^^^ b ^^^ (b >>> 1)) &&& 1
def sample (w d k a b : Nat) :=
  let u := expand w d 4
  let offset := 6*dy d+dx d
  let origin := 6*(k/4)+k%4
  mix (get u (origin + (6*b+a) + offset)) (get u (origin + (6*b+a) + (7-offset)))

theorem mixPack (a b : Triple) :
    mix (pack a) (pack b) = (a.1 ^^ (b.1 ^^ b.2.1)).toNat := by
  rcases a with ⟨a,b₁,c⟩
  rcases b with ⟨d,e,f⟩
  cases a <;> cases b₁ <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem lowCorrect (d : Nat) (hd : d < 8) :
    dx d ≤ 1 ∧ dy d ≤ 1 ∧ dx d = (1+d%2+d/4)%2 ∧ dy d = (1+d/2%2+d/4)%2 := by
  exact (by decide : ∀ z : Fin 8, dx z ≤ 1 ∧ dy z ≤ 1 ∧ dx z = (1+z.val%2+z.val/4)%2 ∧
    dy z = (1+z.val/2%2+z.val/4)%2) ⟨d,hd⟩

theorem sampleOk (w d k a b : Nat) (N x y : Int) (t : Nat) (h : Window w N x y t)
    (hd : d < 8) (hk : k < 16) (ha : a ≤ 1) (hb : b ≤ 1) :
    let i := (dx d : Int)
    let j := (dy d : Int)
    let X := 2*x+↑(d%2)+↑(k%4)-2
    let Y := 2*y+↑(d/2%2)+↑(k/4)-2
    let f := A (2*t+d/4) (delta (2*N))
    let g := plus f (F (2*t+d/4) (delta (2*N)))
    sample w d k a b = (f (X+i+a) (Y+j+b) ^^ g (X+(1-i)+a) (Y+(1-j)+b)).toNat := by
  obtain ⟨hi,hj,_⟩ := lowCorrect d hd
  unfold sample
  dsimp only
  rw [show 6*(k/4)+k%4+(6*b+a)+(6*dy d+dx d) =
      6*(k/4+dy d+b)+(k%4+dx d+a) by omega,
    show 6*(k/4)+k%4+(6*b+a)+(7-(6*dy d+dx d)) =
      6*(k/4+(1-dy d)+b)+(k%4+(1-dx d)+a) by omega,
    expandSix w d N x y t h hd _ _ (by omega) (by omega),
    expandSix w d N x y t h hd _ _ (by omega) (by omega), mixPack]
  simp only [triple, plus]
  congr 4 <;> omega

def computed (w d k : Nat) :=
  sample w d k 0 0 ^^^ sample w d k 1 0 ^^^ sample w d k 0 1 ^^^ sample w d k 1 1

theorem toNatXor (a b : Bool) : (a ^^ b).toNat = a.toNat ^^^ b.toNat := by
  cases a <;> cases b <;> rfl

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem computedOk (w d k : Nat) (N x y : Int) (t : Nat) (h : Window w N x y t)
    (hd : d < 8) (hk : k < 16) :
    let i := (dx d : Int)
    let j := (dy d : Int)
    let X := 2*x+↑(d%2)+↑(k%4)-2
    let Y := 2*y+↑(d/2%2)+↑(k/4)-2
    let f := A (2*t+d/4) (delta (2*N))
    let g := plus f (F (2*t+d/4) (delta (2*N)))
    computed w d k = (tile f (X+i) (Y+j) ^^ tile g (X+(1-i)) (Y+(1-j))).toNat := by
  unfold computed
  rw [sampleOk w d k 0 0 N x y t h hd hk (by decide) (by decide),
    sampleOk w d k 1 0 N x y t h hd hk (by decide) (by decide),
    sampleOk w d k 0 1 N x y t h hd hk (by decide) (by decide),
    sampleOk w d k 1 1 N x y t h hd hk (by decide) (by decide)]
  simp only [← toNatXor, Int.natCast_zero, Int.natCast_one, Int.add_zero, tile]
  congr 1
  ac_rfl


end OneBit.Refine
