import OneBit.Refine

/-!
the terminal digit chooses the two corners in the impulse formula.
the fold then writes the board differences in raster order, starting
with the most significant bit at pixel (-2,-2).
-/
namespace OneBit.Readout
open Wave Closure Refine

def raster (u : Grid) : Nat :=
  (List.range 16).foldl (fun z (k : Nat) => 2*z + (u (↑(k%4)-2) (↑(k/4)-2)).toNat) 0

def Outside (n x y : Int) : Prop :=
  ∀ a b : Int, -2 ≤ a → a < 2 → -2 ≤ b → b < 2 →
    move (-x-1) (-y-1) (delta n) a b = false

def difference (n x y : Int) (t : Nat) (u : Grid) : Grid :=
  plus (board (odd t) (plus u (move (-x-1) (-y-1) (delta n))) t) (board (odd t) u t)

private theorem fold_bits (l : List Nat) (f g : Nat → Nat)
    (eq : ∀ k ∈ l, f k = g k) (init : Nat) :
    l.foldl (fun z k => 2*z + f k) init = l.foldl (fun z k => 2*z + g k) init := by
  induction l generalizing init with
  | nil => rfl
  | cons k ks ih =>
    rw [List.foldl_cons, List.foldl_cons, eq k (by simp)]
    exact ih (fun i h => eq i (by simp [h])) _

theorem packed_bits (w d : Nat) :
    readFour w d = (List.range 16).foldl (fun z k => 2*z + computed w d k) 0 := by
  unfold readFour
  dsimp only
  apply fold_bits
  intro k _
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor]
  rfl

theorem single_bit (w d k : Nat) (N x y : Int) (t : Nat) (u : Grid)
    (hd : d < 8) (hk : k < 16) (hw : Window w N x y t)
    (outside : Outside (2*N) (2*x+↑(d%2)) (2*y+↑(d/2%2))) :
    computed w d k =
      (difference (2*N) (2*x+↑(d%2)) (2*y+↑(d/2%2)) (2*t+d/4) u
        (↑(k%4)-2) (↑(k/4)-2)).toNat := by
  obtain ⟨_,_,hx,hy⟩ := lowCorrect d hd
  have ax : (1 + (2*x+↑(d%2)) + ↑(2*t+d/4))%2 = (dx d : Int) := by omega
  have ay : (1 + (2*y+↑(d/2%2)) + ↑(2*t+d/4))%2 = (dy d : Int) := by omega
  have h := pixel N (2*x+↑(d%2)) (2*y+↑(d/2%2)) (↑(k%4)-2) (↑(k/4)-2)
    (2*t+d/4) u (outside _ _ (by omega) (by omega) (by omega) (by omega))
  dsimp only at h
  rw [ax, ay] at h
  rw [computedOk w d k N x y t hw hd hk]
  simpa only [Int.add_sub_assoc, difference, plus] using congrArg Bool.toNat h.symm

theorem from_window (w d : Nat) (N x y : Int) (t : Nat) (u : Grid)
    (hd : d < 8) (hw : Window w N x y t)
    (outside : Outside (2*N) (2*x+↑(d%2)) (2*y+↑(d/2%2))) :
    readFour w d =
      raster (difference (2*N) (2*x+↑(d%2)) (2*y+↑(d/2%2)) (2*t+d/4) u) := by
  rw [packed_bits]
  unfold raster
  apply fold_bits
  intro k hk
  exact single_bit w d k N x y t u hd (List.mem_range.mp hk) hw outside

/-- appending a bit to a mask commutes with xor. -/
private theorem append_xor (m n : Nat) (a b : Bool) :
    2*(m ^^^ n) + (a ^^ b).toNat = (2*m + a.toNat) ^^^ (2*n + b.toNat) := by
  symm
  rw [← Nat.div_add_mod ((2*m + a.toNat) ^^^ (2*n + b.toNat)) 2, Nat.xor_div_two]
  have r := Nat.xor_mod_two_pow (a := 2*m + a.toNat) (b := 2*n + b.toNat) (n := 1)
  rw [Nat.pow_one] at r
  rw [r]
  have md (i : Nat) (j : Bool) : (2*i+j.toNat)/2 = i ∧ (2*i+j.toNat)%2 = j.toNat := by
    cases j <;> simp <;> omega
  rw [(md m a).1, (md n b).1, (md m a).2, (md n b).2, toNatXor]

theorem raster_plus (u v : Grid) : raster (plus u v) = raster u ^^^ raster v := by
  let emit (g : Grid) (z k : Nat) := 2*z + (g (↑(k%4)-2) (↑(k/4)-2)).toNat
  have aux (l : List Nat) (m n : Nat) :
      l.foldl (emit (plus u v)) (m ^^^ n) =
      l.foldl (emit u) m ^^^ l.foldl (emit v) n := by
    induction l generalizing m n with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
      simp only [emit, plus, append_xor]
      exact ih _ _
  exact aux (List.range 16) 0 0

theorem raster_bound (u : Grid) : raster u < 65536 := by
  let put (z k : Nat) := 2*z + (u (↑(k%4)-2) (↑(k/4)-2)).toNat
  have aux (n : Nat) : (List.range n).foldl put 0 < 2^n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
      unfold put at *
      cases u (↑(k%4)-2) (↑(k/4)-2) <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  exact aux 16

theorem difference_eq (n x y : Int) (t : Nat) (u : Grid) :
    difference n x y t u = board (odd t) (move (-x-1) (-y-1) (delta n)) t := by
  unfold difference
  rw [linear, cancel]

end OneBit.Readout
