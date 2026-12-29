import OneBit.Geometry

/-! on the three by three torus, a point impulse leaves the axes empty away
    from the origin. the origin and the four off-axis cells each follow one
    short cycle. check a full cycle against the wave recurrence, including
    the wrap, then use induction for arbitrary ages. -/
namespace OneBit.Odd
open Wave Closure

-- hexadecimal digits, earliest on the right, store a + 2f + 4g.
def originCode (t : Nat) : Nat := (0x2534 >>> (4*(t%4))) &&& 7
def diagonalCode (t : Nat) : Nat := (0x027651136740 >>> (4*(t%12))) &&& 7

def localCell (x y : Int) (t : Nat) : Triple :=
  let w := if x%3 = 0 then (if y%3 = 0 then originCode t else 0)
           else (if y%3 = 0 then 0 else diagonalCode t)
  (w.testBit 0, w.testBit 1, w.testBit 2)

def updateCell (x y : Int) (t : Nat) : Triple :=
  let now := localCell x y t
  let g := fun i j => (localCell i j t).2.2
  (now.1 ^^ now.2.2, now.2.2, H g x y ^^ now.2.1)

-- these 108 equations determine the next triple at every residue.
theorem update_table : ∀ x y : Fin 3, ∀ t : Fin 12,
    localCell x.val y.val (t.val+1) = updateCell x.val y.val t.val := by
  decide +kernel

-- mark the multiples of three among x-1, x, x+1 and x+2.
def taps (x : Int) (stride : Nat) : Nat :=
  if x%3 = 0 then 1 <<< stride
  else if x%3 = 1 then 1 + (1 <<< (3*stride))
  else 1 <<< (2*stride)

-- row and column masks multiply to mark the origin in a packed window.
-- their complements select the four off-axis residues.
def seed (x y : Int) (t : Nat) : Nat :=
  let hx := taps x 3
  let hy := taps y 12
  hx*hy*originCode t + (0x249-hx)*(0x1001001001-hy)*diagonalCode t

-- check the packing separately from the evolution.
theorem read_table : ∀ x y : Fin 3, ∀ t : Fin 12, ∀ i j : Fin 4,
    get (seed x.val y.val t.val) (4*j.val+i.val) =
    Refine.pack (localCell (↑x.val+i.val-1) (↑y.val+j.val-1) t.val) := by
  decide +kernel

theorem seed_mod_time (x y : Int) (t : Nat) : seed x y t = seed x y (t%12) := by
  have e : t%12%4 = t%4 := by omega
  simp only [seed, originCode, diagonalCode, Nat.mod_mod, e]

theorem seed_mod (x y : Int) (t : Nat) : seed x y t = seed (x%3) (y%3) (t%12) := by
  rw [seed_mod_time x y t]
  simp only [seed, taps, Int.emod_emod]

-- each window contains all nine residues, so none returns early.
theorem seed_return (x y : Int) (t : Nat) : seed x y t = seed x y 0 ↔ t%12 = 0 := by
  have h : ∀ i j : Fin 3, ∀ s : Fin 12,
      seed i.val j.val s.val = seed i.val j.val 0 ↔ s.val = 0 := by decide +kernel
  rw [seed_mod x y t, seed_mod x y 0]
  simpa only [Int.toNat_of_nonneg (show 0 ≤ x%3 by omega),
    Int.toNat_of_nonneg (show 0 ≤ y%3 by omega)] using
    h ⟨(x%3).toNat, by omega⟩ ⟨(y%3).toNat, by omega⟩ ⟨t%12, by omega⟩

theorem cell_congr {x y a b : Int} {t s : Nat} (hx : x%3 = a%3) (hy : y%3 = b%3)
    (ht : t%12 = s%12) : localCell x y t = localCell a b s := by
  have e : t%4 = s%4 := by omega
  simp only [localCell, originCode, diagonalCode, hx, hy, ht, e]

theorem update_succ (x y : Int) (t : Nat) : localCell x y (t+1) = updateCell x y t := by
  let i : Fin 3 := ⟨(x%3).toNat, by omega⟩
  let j : Fin 3 := ⟨(y%3).toNat, by omega⟩
  let u : Fin 12 := ⟨t%12, by omega⟩
  have xi : x%3 = (i.val:Int)%3 := by dsimp [i]; omega
  have yj : y%3 = (j.val:Int)%3 := by dsimp [j]; omega
  have tu : t%12 = u.val%12 := by dsimp [u]; omega
  rw [cell_congr (t:=t+1) (s:=u.val+1) xi yj (by omega), update_table i j u]
  simp only [updateCell, H, X, Y]
  repeat first | apply cell_congr <;> omega | rfl | congr 1

theorem local_eq (t : Nat) (x y : Int) : localCell x y t = triple 3 t x y := by
  induction t generalizing x y with
  | zero =>
    by_cases a : x%3 = 0 <;> by_cases b : y%3 = 0 <;>
      simp [localCell, a, b, triple, delta, A, F, Z, originCode, diagonalCode] <;> decide
  | succ t ih =>
    rw [update_succ]
    simp only [updateCell, ih, triple, A.eq_2, F.eq_3 (delta 3) t, plus, H, X, Y]

theorem seed_window (x y : Int) (t : Nat) : Refine.Window (seed x y t) 3 x y t := by
  intro i j hi hj
  have h := read_table ⟨(x%3).toNat, by omega⟩ ⟨(y%3).toNat, by omega⟩
    ⟨t%12, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ x%3 by omega),
             Int.toNat_of_nonneg (show 0 ≤ y%3 by omega)] at h
  rw [seed_mod, h, ← local_eq]
  congr 1
  apply cell_congr <;> omega

end OneBit.Odd
