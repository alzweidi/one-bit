import OneBit.GeneralFar

/-! reading five rows after two refinements. only the spatial bounds enter
    the argument that the initial impulse misses the observation window. -/
namespace OneBit.Odd
open Geometry General Wave Closure

def Spatial (q : Int) (p : Point) : Prop :=
  -2*q ≤ p.x ∧ p.x < 2*q ∧ -2*q ≤ p.y ∧ p.y < 2*q

private def bits (n : Nat) (u : Grid) : Nat :=
  (List.range n).foldl (fun z (k : Nat) => 2*z + (u (↑(k%4)-2) (↑(k/4)-2)).toNat) 0

/-- the first pixel is the most significant bit. -/
def encode (m : Mask 4 5) : Nat :=
  bits 20 fun x y =>
    m ⟨(x+2)%4-2, by unfold inside; omega⟩ ⟨(y+2)%5-2, by unfold inside; omega⟩

def raster (w d e : Nat) : Nat :=
  encode (observe 4 5 (refineFrame (refineFrame (seedFrame w) d) e))

private theorem clear {q : Int} {p : Point} (hq : 4 ≤ q) (v : Spatial q p)
    (ext : exterior 4 5 p) {a b : Int} (ha : inside 4 a) (hb : inside 5 b) :
    move (-p.x-1) (-p.y-1) (delta (4*q)) a b = false := by
  have v₀ : valid q {p with t := 0} := by
    simp only [valid]
    unfold Spatial at v
    omega
  exact clears (by omega) (by omega) v₀ ext ha hb

private theorem observe_spatial {q : Int} {p : Point} {z : Frame} (u : Grid)
    (hq : 4 ≤ q) (v : Spatial q p) (ext : exterior 4 5 p) (tr : Tracks 4 q p z) :
    observe 4 5 z = read q 4 5 p u := by
  funext a b
  have ha := a.property
  have hb := b.property
  have e := clear hq v ext ha hb
  have sideEq : 4*q = 2*(2*q) := by omega
  rw [sideEq] at e
  have r := pixel (2*q) p.x p.y a.val b.val p.t u e
  have ij := tr.2 (by decide)
  dsimp only at r
  rw [← sideEq, ← ij.1, ← ij.2] at r
  unfold inside at ha hb
  unfold observe
  rw [patch_eq tr.1 _ _ _ (by omega) (by omega), patch_eq tr.1 _ _ _ (by omega) (by omega),
      patch_field, patch_field]
  simp only [Int.add_assoc] at r
  exact r.symm

theorem raster_eq {q : Int} {p : Point} {w d e : Nat}
    (h : Refine.Window w (4*q) p.x p.y p.t) (hd : d < 8) (he : e < 8) (hq : 3 ≤ q)
    (validxy : Spatial (4*q) (child (child p d) e))
    (ext : exterior 4 5 (child (child p d) e)) (u : Grid) :
    raster w d e = encode (read (4*q) 4 5 (child (child p d) e) u) := by
  have a : Holds q p (w*8) := by simpa [Holds] using h
  have tr : Tracks 1 q p (seedFrame w) := by simpa using tracks_seed a
  have tr' := tracks_child (tracks_child tr hd) he
  rw [show 2*(2*q) = 4*q by omega] at tr'
  unfold raster
  rw [observe_spatial u (by omega) validxy ext tr']

private theorem bits_succ (n : Nat) (u : Grid) :
    bits (n+1) u = 2 * bits n u + (u (↑(n%4)-2) (↑(n/4)-2)).toNat := by
  unfold bits
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem encode_read (q : Int) (p : Point) (u : Grid) :
    encode (read q 4 5 p u) = bits 20 (Readout.difference (4*q) p.x p.y p.t u) := by
  unfold encode
  suffices h : ∀ n : Nat, n ≤ 20 →
      bits n (fun x y => read q 4 5 p u ⟨(x+2)%4-2, by unfold inside; omega⟩
        ⟨(y+2)%5-2, by unfold inside; omega⟩) =
      bits n (Readout.difference (4*q) p.x p.y p.t u) from h 20 (by decide)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bits_succ, bits_succ, ih (by omega)]
    have a : ((↑(n%4)-2 : Int)+2)%4-2 = ↑(n%4)-2 := by omega
    have b : ((↑(n/4)-2 : Int)+2)%5-2 = ↑(n/4)-2 := by omega
    simp only [General.read, a, b]

private theorem bits_prefix (u : Grid) : bits 20 u / 16 = Readout.raster u := by
  have step (n : Nat) : bits (n+1) u / 2 = bits n u := by
    rw [bits_succ]
    cases u (↑(n%4)-2) (↑(n/4)-2) <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  rw [show 16 = 2 * 2 * 2 * 2 by decide, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, step 19, step 18, step 17, step 16]
  rfl

/-- removing the last row recovers the four-row mask used in the dyadic catalogue. -/
theorem prefix_eq {q : Int} {p : Point} {w d e : Nat}
    (h : Refine.Window w (4*q) p.x p.y p.t) (hd : d < 8) (he : e < 8) (hq : 3 ≤ q)
    (validxy : Spatial (4*q) (child (child p d) e))
    (ext : exterior 4 5 (child (child p d) e)) (u : Grid) :
    encode (read (4*q) 4 5 (child (child p d) e) u) / 16 = readFour (expand w d 2) e := by
  rw [encode_read, bits_prefix]
  have outside : Readout.Outside (4*(4*q)) (child (child p d) e).x (child (child p d) e).y := by
    intro a b al ah bl bh
    exact clear (by omega) validxy ext (by unfold inside; omega) (by unfold inside; omega)
  rw [show 4*(4*q) = 2*(2*(4*q)) by omega] at outside ⊢
  exact (Readout.from_window _ _ _ _ _ _ u he (Refine.expandWindow _ _ _ _ _ _ h hd) outside).symm

end OneBit.Odd
