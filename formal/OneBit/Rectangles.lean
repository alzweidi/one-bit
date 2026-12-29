import Std

/-! dual support theorem for a rectangle, with periodic boundary conditions.
coordinates are relative to its top-left corner. all indices are on the universal cover.
periodicity of the fields themselves is unnecessary. -/
namespace OneBit.Rectangles

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

private theorem distribute (a b c d e f g h : Bool) :
    ((a ^^ e) ^^ (b ^^ f) ^^ (c ^^ g) ^^ (d ^^ h)) =
    ((a ^^ b ^^ c ^^ d) ^^ (e ^^ f ^^ g ^^ h)) := by ac_rfl

private theorem cancel (a b : Bool) : (a ^^ (b ^^ a)) = b := by
  cases a <;> cases b <;> rfl

private theorem cancel_left (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

abbrev Plane := Int → Int → Bool

def parity (g : Plane) (x y : Int) : Bool :=
  g x y ^^ g (x+1) y ^^ g x (y+1) ^^ g (x+1) (y+1)

def anchor (p x : Int) : Int := x - (x-p)%2

def layer (p r : Int) (g : Plane) : Plane :=
  fun x y => g x y ^^ parity g (anchor p x) (anchor r y)

def tiles (p r : Int) (g : Plane) : Plane :=
  fun x y => if (x-p)%2 = 0 ∧ (y-r)%2 = 0 then parity g x y else false

def corners (q : Plane) (x y : Int) : Bool :=
  q (x-1) (y-1) ^^ q (x+1) (y-1) ^^ q (x-1) (y+1) ^^ q (x+1) (y+1)

def evolves (p r : Int) (v : Nat → Plane) : Prop :=
  ∀ t, v (t+1) = layer (p+t) (r+t) (v t)

def sums (p r : Int) (v : Nat → Plane) (t : Nat) :=
  tiles (p+t) (r+t) (v t)

theorem anchor_zero {p x : Int} (h : (x-p)%2 = 0) :
    anchor p x = x ∧ anchor p (x+1) = x := by
  unfold anchor
  omega

theorem anchor_one {p x : Int} (h : (x-p)%2 = 1) :
    anchor p x = x-1 ∧ anchor p (x+1) = x+1 := by
  unfold anchor
  omega

theorem parity_fixed {p r x y : Int} (g : Plane)
    (hx : (x-p)%2 = 0) (hy : (y-r)%2 = 0) :
    parity (layer p r g) x y = parity g x y := by
  obtain ⟨u,v⟩ := anchor_zero hx
  obtain ⟨s,t⟩ := anchor_zero hy
  unfold parity layer
  simp only [u,v,s,t]
  rw [distribute]
  simp

theorem layer_inverse (p r : Int) (g : Plane) :
    layer p r (layer p r g) = g := by
  funext x y
  have hx : (anchor p x-p)%2 = 0 := by unfold anchor; omega
  have hy : (anchor r y-r)%2 = 0 := by unfold anchor; omega
  change ((g x y ^^ parity g _ _) ^^ parity (layer p r g) _ _) = _
  rw [parity_fixed g hx hy]
  simp

theorem changed {p r x y : Int} (g : Plane)
    (hx : (x-p)%2 = 1) (hy : (y-r)%2 = 1) :
    parity (layer p r g) x y = (parity g x y ^^ corners (tiles p r g) x y) := by
  obtain ⟨u,v⟩ := anchor_one hx
  obtain ⟨s,t⟩ := anchor_one hy
  have a : (x-1-p)%2 = 0 := by omega
  have b : (x+1-p)%2 = 0 := by omega
  have c : (y-1-r)%2 = 0 := by omega
  have d : (y+1-r)%2 = 0 := by omega
  unfold parity layer corners tiles
  simp only [u,v,s,t,a,b,c,d, and_self, ite_true]
  exact distribute ..

def Wave (q : Nat → Plane) : Prop :=
  ∀ (t : Nat) x y, q (t+2) x y = (q t x y ^^ corners (q (t+1)) x y)

theorem recurrence {p r : Int} {v : Nat → Plane} (e : evolves p r v) :
    Wave (sums p r v) := by
  intro i x y
  unfold sums
  by_cases h : (x-(p+i))%2 = 0 ∧ (y-(r+i))%2 = 0
  · have a : (x-(p+↑(i+2)))%2 = 0 := by omega
    have b : (y-(r+↑(i+2)))%2 = 0 := by omega
    have c : (x-(p+↑(i+1)))%2 = 1 := by omega
    have d : (y-(r+↑(i+1)))%2 = 1 := by omega
    change (if _ then parity _ x y else false) = ((if _ then parity _ x y else false) ^^ _)
    rw [ite_eq_left ⟨a,b⟩, ite_eq_left h, e (i+1), changed _ c d, e i, parity_fixed _ h.1 h.2]
  · have a : ¬((x-(p+↑(i+2)))%2 = 0 ∧ (y-(r+↑(i+2)))%2 = 0) := by omega
    have b : ¬((x-1-(p+↑(i+1)))%2 = 0 ∧ (y-1-(r+↑(i+1)))%2 = 0) := by omega
    have c : ¬((x+1-(p+↑(i+1)))%2 = 0 ∧ (y-1-(r+↑(i+1)))%2 = 0) := by omega
    have d : ¬((x-1-(p+↑(i+1)))%2 = 0 ∧ (y+1-(r+↑(i+1)))%2 = 0) := by omega
    have f : ¬((x+1-(p+↑(i+1)))%2 = 0 ∧ (y+1-(r+↑(i+1)))%2 = 0) := by omega
    simp only [corners, tiles, ite_eq_right h, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d, ite_eq_right f]
    rfl

/-- a cell lies in one of the periodic copies of a length-w interval. -/
def Cell (n w x : Int) : Prop := ∃ k : Int, k*n ≤ x ∧ x+1 ≤ w+k*n

/-- both cells of an edge lie in one copy of the inset by s. -/
def Edge (n w s x : Int) : Prop := ∃ k : Int, s+k*n ≤ x ∧ x+2+s ≤ w+k*n

def Supported (n w h : Int) (v : Plane) : Prop :=
  ∀ x y, v x y = true → Cell n w x ∧ Cell n h y

def Inset (n w h s : Int) (q : Plane) : Prop :=
  ∀ x y, q x y = true → Edge n w s x ∧ Edge n h s y

theorem sep {n k l : Int} (hn : 0 < n) (h : k < l) : k*n + n ≤ l*n := by
  have g := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ l by omega) (show 0 ≤ n by omega)
  rw [Int.add_mul, Int.one_mul] at g
  exact g

theorem join {n w x : Int} (hw : w+2 ≤ n) (hn : 0 < n)
    (a : Cell n w x) (b : Cell n w (x+1)) : Edge n w 0 x := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  refine ⟨k, ?_⟩
  by_cases h : k < l
  · have := sep hn h
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show l ≤ k by omega) (show 0 ≤ n by omega)
    omega

theorem initialInset {n w h p r : Int} {g : Plane}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n)
    (a : Supported n w h g) (b : Supported n w h (layer p r g)) :
    Inset n w h 0 (tiles p r g) := by
  intro x y z
  unfold tiles at z
  split at z
  · rename_i m
    obtain ⟨u,v⟩ := anchor_zero m.1
    obtain ⟨s,t⟩ := anchor_zero m.2
    have D (i j : Int) (hi : anchor p i = x) (hj : anchor r j = y) :
        Cell n w i ∧ Cell n h j := by
      cases e : g i j
      · apply b
        simp [layer,e,hi,hj,z]
      · exact a i j e
    have A := D x y u s
    have B := D (x+1) (y+1) v t
    exact ⟨join hw hn A.1 B.1, join hh hn A.2 B.2⟩
  · contradiction

/-- the four sites just beyond the two ends cannot start a whole tile. -/
theorem gap {n w s x : Int} (hn : 0 < n) (hw : w+2 ≤ n) (hs : 0 ≤ s)
    (k : Int) (f : (s+k*n-2 ≤ x ∧ x < s+k*n) ∨
                  (w+k*n-2-s < x ∧ x ≤ w+k*n-s)) : ¬ Edge n w s x := by
  rintro ⟨l,hl⟩
  by_cases e : k < l
  · have := sep hn e
    omega
  by_cases d : l < k
  · have := sep hn d
    omega
  have : k = l := by omega
  subst l
  omega

theorem column {n w h s x y : Int} {q : Plane}
    (hn : 0 < n) (hh : h+2 ≤ n) (hs : 0 ≤ s)
    (a : Inset n w h s q) (z : q x y = true)
    (same : ∀ j, q x j = q x (j+2)) : False := by
  obtain ⟨k,hk⟩ := (a x y z).2
  have onAll (i : Nat) : q x (y + 2*i) = true := by
    induction i with
    | zero => simpa using z
    | succ i ih =>
      rw [show y + 2*↑(i+1) = (y + 2*i)+2 by omega, ← same]
      exact ih
  let i := ((h + k*n - s - y)/2).toNat
  have bad := (a _ _ (onAll i)).2
  apply gap hn hh hs k _ bad
  right
  unfold i
  omega

theorem peelX {n w h s : Int} {q : Nat → Plane} {i : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n) (hs : 0 ≤ s)
    (e : Wave q) (a : Inset n w h s (q i)) (b : Inset n w h s (q (i+1)))
    (c : Inset n w h s (q (i+2))) (x y : Int) (z : q (i+1) x y = true) :
    Edge n w (s+1) x := by
  obtain ⟨k,hk⟩ := (b x y z).1
  have zero {g : Plane} (A : Inset n w h s g) {u : Int} (B : ¬ Edge n w s u) (j : Int) :
      g u j = false := by
    cases G : g u j
    · rfl
    · exact (B (A _ _ G).1).elim
  have off {u : Int} (B : ¬ Edge n w s u) (j : Int) :
      corners (q (i+1)) u (j+1) = false := by
    have C := e i u (j+1)
    rw [zero a B, zero c B, Bool.false_xor] at C
    exact C.symm
  by_cases left : x = s+k*n
  · exfalso
    apply column hn hh hs b z
    intro j
    have C := off (u:=x-1) (gap hn hw hs k (by omega)) j
    have B := zero b (u:=x-1-1) (gap hn hw hs k (by omega))
    simp only [corners, B, Int.sub_add_cancel, Int.add_sub_cancel,
      show j+1+1 = j+2 by omega, Bool.false_xor, Bool.xor_false] at C
    generalize q (i+1) x j = u, q (i+1) x (j+2) = v at C ⊢
    cases u <;> cases v <;> first | rfl | contradiction
  by_cases right : x+2+s = w+k*n
  · exfalso
    apply column hn hh hs b z
    intro j
    have C := off (u:=x+1) (gap hn hw hs k (by omega)) j
    have B := zero b (u:=x+1+1) (gap hn hw hs k (by omega))
    simp only [corners, B, Int.add_sub_cancel, show j+1+1 = j+2 by omega,
      Bool.xor_false] at C
    generalize q (i+1) x j = u, q (i+1) x (j+2) = v at C ⊢
    cases u <;> cases v <;> first | rfl | contradiction
  exact ⟨k, by omega⟩

def transpose (q : Plane) : Plane := fun x y => q y x

theorem swap {n w h s : Int} {q : Plane} (a : Inset n w h s q) :
    Inset n h w s (transpose q) := fun x y z => And.symm (a y x z)

theorem waveSwap {q : Nat → Plane} (e : Wave q) :
    Wave (fun i => transpose (q i)) := by
  intro i x y
  simp only [corners, transpose]
  rw [e i y x]
  unfold corners
  ac_rfl

theorem peel {n w h s : Int} {q : Nat → Plane} {i : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n) (hs : 0 ≤ s)
    (e : Wave q) (a : Inset n w h s (q i)) (b : Inset n w h s (q (i+1)))
    (c : Inset n w h s (q (i+2))) :
    Inset n w h (s+1) (q (i+1)) := by
  intro x y z
  exact ⟨peelX hn hw hh hs e a b c x y z,
         peelX hn hh hw hs (waveSwap e) (swap a) (swap b) (swap c) y x z⟩

def Hidden (n w h : Int) (L : Nat) (v : Nat → Plane) : Prop :=
  ∀ i, i ≤ L → Supported n w h (v i)

theorem boundaryRemoval {n w h p r : Int} {v : Nat → Plane} {L : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n)
    (e : evolves p r v) (a : Hidden n w h L v)
    (s i : Nat) (lo : s ≤ i) (hi : i+s < L) :
    Inset n w h s (sums p r v i) := by
  induction s generalizing i with
  | zero =>
    have b := a (i+1) (by omega)
    rw [e i] at b
    exact initialInset hn hw hh (a i (by omega)) b
  | succ s ih =>
    cases i with
    | zero => omega
    | succ i =>
      exact peel hn hw hh (by omega) (recurrence e) (ih i (by omega) (by omega))
        (ih (i+1) (by omega) (by omega)) (ih (i+2) (by omega) (by omega))

/-! the converse. a single wave step expands the support by at most one cell.
the two middle supports control every other time. -/

def depth (L i : Nat) : Nat := min i (L-1-i)
def middle (L : Nat) : Nat := (L-1)/2

theorem expand {n w s t x y : Int} (a : Edge n w t y)
    (b : x-s ≥ y-t) (c : x+s ≤ y+t) : Edge n w s x := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k, by omega⟩

theorem propagate {n w h s t u : Int} {a b c : Plane}
    (A : Inset n w h u a) (B : Inset n w h t b) (hu : s ≤ u) (ht : s+1 ≤ t)
    (step : ∀ x y, c x y = (a x y ^^ corners b x y)) : Inset n w h s c := by
  intro x y z
  have F (i j : Int) (hi : x-1 ≤ i ∧ i ≤ x+1) (hj : y-1 ≤ j ∧ j ≤ y+1) (M : b i j = true) :
      Edge n w s x ∧ Edge n h s y := by
    obtain ⟨l,r⟩ := B i j M
    exact ⟨expand l (by omega) (by omega), expand r (by omega) (by omega)⟩
  cases e : a x y
  · cases l : b (x-1) (y-1)
    · cases r : b (x+1) (y-1)
      · cases q : b (x-1) (y+1)
        · cases p : b (x+1) (y+1)
          · simp [step,corners,e,l,r,q,p] at z
          · exact F _ _ (by omega) (by omega) p
        · exact F _ _ (by omega) (by omega) q
      · exact F _ _ (by omega) (by omega) r
    · exact F _ _ (by omega) (by omega) l
  · have C := A x y e
    exact ⟨expand C.1 (by omega) (by omega), expand C.2 (by omega) (by omega)⟩

theorem waveBack {q : Nat → Plane} (e : Wave q) (i : Nat) (x y : Int) :
    q i x y = (q (i+2) x y ^^ corners (q (i+1)) x y) := by
  rw [e i x y]
  simp

theorem fromMiddle {n w h : Int} {L : Nat} {q : Nat → Plane}
    (e : Wave q) (a : Inset n w h (depth L (middle L)) (q (middle L)))
    (b : Inset n w h (depth L (middle L + 1)) (q (middle L + 1)))
    (i : Nat) (hi : i < L) : Inset n w h (depth L i) (q i) := by
  have G (d : Nat) : ∀ j : Nat, j < L → middle L ≤ j+d → j ≤ middle L+1+d →
      Inset n w h (depth L j) (q j) := by
    induction d with
    | zero =>
      intro j _ u v
      rcases (show j = middle L ∨ j = middle L+1 by omega) with z | z
      · exact z.symm ▸ a
      · exact z.symm ▸ b
    | succ d ih =>
      intro j hj u v
      by_cases lt : j < middle L
      · apply propagate (ih (j+2) (by unfold middle at *; omega) (by omega) (by omega))
          (ih (j+1) (by unfold middle at *; omega) (by omega) (by omega)) _ _ (waveBack e j)
        all_goals unfold depth middle at *; omega
      by_cases gt : middle L+1 < j
      · obtain ⟨k,rfl⟩ : ∃ k, j = k + 2 := ⟨j-2, by omega⟩
        apply propagate (ih k (by omega) (by omega) (by omega))
          (ih (k+1) (by omega) (by omega) (by omega)) _ _ (e k)
        all_goals unfold depth middle at *; omega
      exact ih j hj (by omega) (by omega)
  exact G L i hi (by unfold middle; omega) (by omega)

theorem supportedStep {n w h p r s : Int} {v : Plane}
    (hs : 0 ≤ s) (a : Inset n w h s (tiles p r v)) :
    Supported n w h v ↔ Supported n w h (layer p r v) := by
  have F (x y : Int) (g : parity v (anchor p x) (anchor r y) = true) :
      Cell n w x ∧ Cell n h y := by
    have hx : (anchor p x-p)%2 = 0 := by unfold anchor; omega
    have hy : (anchor r y-r)%2 = 0 := by unfold anchor; omega
    have k := a (anchor p x) (anchor r y) (by simp [tiles,hx,hy,g])
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := k
    unfold anchor at hi hj
    exact ⟨⟨i, by omega⟩,⟨j, by omega⟩⟩
  constructor <;> intro B x y z
  · cases e : parity v (anchor p x) (anchor r y)
    · exact B x y (by simpa [layer,e] using z)
    · exact F x y e
  · cases e : parity v (anchor p x) (anchor r y)
    · exact B x y (by simp [layer,e,z])
    · exact F x y e

theorem previousSums {p r : Int} {v : Nat → Plane} (e : evolves p r v) (i : Nat) :
    tiles (p+i) (r+i) (v (i+1)) = sums p r v i := by
  rw [e i]
  funext x y
  unfold sums tiles
  split
  · rename_i g
    exact parity_fixed _ g.1 g.2
  · rfl

/-- it suffices to inspect a single plane and both families of tile sums on it. -/
def MiddleCondition (n w h p r : Int) (L : Nat) (g : Plane) : Prop :=
  let j := middle L
  Supported n w h g ∧
  Inset n w h (depth L j) (tiles (p+j) (r+j) g) ∧
  Inset n w h (depth L (j+1)) (tiles (p+↑(j+1)) (r+↑(j+1)) g)

theorem middle_iff {n w h p r : Int} {v : Nat → Plane} {L : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n) (hL : 2 ≤ L)
    (e : evolves p r v) :
    Hidden n w h L v ↔ MiddleCondition n w h p r L (v (middle L + 1)) := by
  unfold MiddleCondition
  dsimp only
  rw [previousSums e]
  constructor
  · intro a
    have B (i : Nat) (hi : i < L) : Inset n w h (depth L i) (sums p r v i) :=
      boundaryRemoval hn hw hh e a _ _ (by unfold depth; omega) (by unfold depth; omega)
    exact ⟨a _ (by unfold middle; omega), B _ (by unfold middle; omega),
      B (middle L + 1) (by unfold middle; omega)⟩
  · rintro ⟨A,B,C⟩
    have T (i : Nat) (hi : i ≤ L) : Supported n w h (v 0) ↔ Supported n w h (v i) := by
      induction i with
      | zero => exact Iff.rfl
      | succ i ih =>
        rw [ih (by omega), e i]
        exact supportedStep (Int.natCast_nonneg (depth L i))
          (fromMiddle (recurrence e) B C i (by omega))
    intro i hi
    exact (T i hi).mp ((T _ (by unfold middle; omega)).mpr A)

theorem oneStep_iff {n w h p r : Int} {v : Nat → Plane}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n) (e : evolves p r v) :
    Hidden n w h 1 v ↔ Supported n w h (v 0) ∧ Inset n w h 0 (sums p r v 0) := by
  constructor
  · intro A
    exact ⟨A 0 (by omega), boundaryRemoval hn hw hh e A 0 0 (by omega) (by omega)⟩
  · rintro ⟨A,B⟩ i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact A
    · rw [e 0]
      exact (supportedStep (by omega : (0:Int) ≤ 0) B).mp A

/-- the same dynamics preserve an even-period lift of a finite torus. -/
def Periodic (n : Int) (g : Plane) : Prop :=
  ∀ x y, g (x+n) y = g x y ∧ g x (y+n) = g x y

theorem periodic_layer {n : Int} {g : Plane} (even : n%2 = 0)
    (a : Periodic n g) (p r : Int) : Periodic n (layer p r g) := by
  have shift (p x : Int) : anchor p (x+n) = anchor p x + n := by unfold anchor; omega
  have X (x y : Int) := (a x y).1
  have Y (x y : Int) := (a x y).2
  intro x y
  unfold layer parity
  simp only [shift,show anchor p x+n+1 = anchor p x+1+n by omega,
    show anchor r y+n+1 = anchor r y+1+n by omega,X,Y,and_self]

def trajectory (p r : Int) (g : Plane) : Nat → Plane
  | 0 => g
  | i+1 => layer (p+i) (r+i) (trajectory p r g i)

theorem evolves_trajectory (p r : Int) (g : Plane) :
    evolves p r (trajectory p r g) := by
  intro i
  rw [trajectory]

theorem periodic_trajectory {n : Int} {g : Plane} (even : n%2 = 0)
    (a : Periodic n g) (p r : Int) (i : Nat) : Periodic n (trajectory p r g i) := by
  induction i with
  | zero => exact a
  | succ i ih =>
    rw [trajectory]
    exact periodic_layer even ih _ _

theorem prescribe {n : Int} (even : n%2 = 0) (p r : Int) (i : Nat)
    (g : Plane) (a : Periodic n g) :
    ∃ f : Plane, Periodic n f ∧ trajectory p r f i = g := by
  induction i generalizing g with
  | zero => exact ⟨g,a,rfl⟩
  | succ i ih =>
    obtain ⟨f,F,E⟩ := ih _ (periodic_layer even a (p+i) (r+i))
    exact ⟨f,F,by rw [trajectory,E,layer_inverse]⟩

/-- on an even torus every admissible middle field occurs. -/
theorem middle_exists_iff {n w h p r : Int} {g : Plane} {L : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n) (hL : 2 ≤ L)
    (even : n%2 = 0) (a : Periodic n g) :
    MiddleCondition n w h p r L g ↔
    ∃ v : Nat → Plane, evolves p r v ∧ (∀ i, Periodic n (v i)) ∧
      v (middle L + 1) = g ∧ Hidden n w h L v := by
  constructor
  · intro M
    obtain ⟨f,F,E⟩ := prescribe even p r (middle L+1) g a
    refine ⟨trajectory p r f, evolves_trajectory p r f, periodic_trajectory even F p r, E, ?_⟩
    rw [middle_iff hn hw hh hL (evolves_trajectory p r f),E]
    exact M
  · rintro ⟨v,e,_,rfl,H⟩
    exact (middle_iff hn hw hh hL e).mp H

theorem noSpace {n w h s : Int} {q : Plane} (a : Inset n w h s q)
    (empty : min w h < 2 + 2*s) : ∀ x y, q x y = false := by
  intro x y
  cases z : q x y
  · rfl
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := a x y z
    omega

theorem noSums {n w h p r : Int} {v : Nat → Plane} {L : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n)
    (hL : min w h + 2 ≤ (L : Int)) (e : evolves p r v)
    (a : Hidden n w h L v) (i : Nat) (hi : i < L) : ∀ x y, sums p r v i x y = false := by
  by_cases tiny : L < 2
  · exact noSpace (boundaryRemoval hn hw hh e a 0 i (by omega) (by omega)) (by omega)
  have M := (middle_iff hn hw hh (by omega : 2 ≤ L) e).mp a
  unfold MiddleCondition at M
  dsimp only at M
  rw [previousSums e] at M
  have A := noSpace M.2.1 (by unfold depth middle; omega)
  have B := noSpace M.2.2 (by unfold depth middle; omega)
  -- the zero field fits any support. use the empty whole-tile support of
  -- a 1 by 1 rectangle to propagate zero by the same two-sided lemma.
  have outside (f : Plane) (s : Int) (z : ∀ x y, f x y = false) : Inset 4 1 1 s f := by
    intro x y E
    rw [z x y] at E
    contradiction
  exact noSpace (fromMiddle (recurrence e)
    (outside _ _ A) (outside _ _ B) i hi) (by omega)

theorem saturated {n w h p r : Int} {v : Nat → Plane} {L : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n)
    (hL : min w h + 2 ≤ (L : Int)) (e : evolves p r v)
    (a : Hidden n w h L v) (i : Nat) (hi : i ≤ L) : v i = v 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega), e i]
    funext x y
    have hx : (anchor (p+i) x-(p+i))%2 = 0 := by unfold anchor; omega
    have hy : (anchor (r+i) y-(r+i))%2 = 0 := by unfold anchor; omega
    have C := noSums hn hw hh hL e a i (by omega) (anchor (p+i) x) (anchor (r+i) y)
    simp [sums,tiles,hx,hy] at C
    simp [layer,C]

theorem layer_period (p r : Int) (i j : Nat) (g : Plane) (h : i%2 = j%2) :
    layer (p+i) (r+i) g = layer (p+j) (r+j) g := by
  have A (u x : Int) : anchor (u+i) x = anchor (u+j) x := by
    unfold anchor
    omega
  funext x y
  simp only [layer, A]

theorem shifted_iff {n w h p r : Int} {v : Nat → Plane} {L : Nat}
    (hn : 0 < n) (hw : w+2 ≤ n) (hh : h+2 ≤ n) (len : 2 ≤ L)
    (hL : min w h + 2 ≤ (L : Int)) (e : evolves p r v) (k : Nat) :
    Hidden n w h L (fun i => v (k+i)) ↔
    Supported n w h (v 0) ∧ ∀ i, v i = v 0 := by
  constructor
  · intro a
    have E : evolves (p+k) (r+k) (fun i => v (k+i)) := by
      intro i
      simp only [← Nat.add_assoc, e (k+i), Int.natCast_add, Int.add_assoc]
    have A := saturated hn hw hh hL E a
    have B (i : Nat) : layer (p+i) (r+i) (v k) = v k := by
      have C : v (k+1) = v k := A 1 (by omega)
      have D : v (k+1+1) = v k := A 2 len
      rw [e k] at C
      rw [e (k+1), show v (k+1) = v k from A 1 (by omega)] at D
      by_cases matchParity : i%2 = k%2
      · exact (layer_period p r i k _ matchParity).trans C
      · exact (layer_period p r i (k+1) _ (by omega)).trans D
    have back (j : Nat) : v (k-j) = v k := by
      induction j with
      | zero => rfl
      | succ j ih =>
        by_cases small : j < k
        · rw [show k-j = k-(j+1)+1 by omega, e (k-(j+1))] at ih
          rw [← layer_inverse (p+↑(k-(j+1))) (r+↑(k-(j+1))) (v (k-(j+1))), ih, B]
        · rwa [show k-(j+1) = k-j by omega]
    have init : v 0 = v k := by simpa using back k
    constructor
    · rw [init]
      exact a 0 (by omega)
    · intro i
      rw [init]
      induction i with
      | zero => exact init
      | succ i ih => rw [e i, ih, B]
  · rintro ⟨s,hist⟩ i _
    change Supported n w h (v (k+i))
    rwa [hist]

/-! direct coordinates for legal pictures, with no linear-algebra library.
use zero padding off the rectangle. at a constrained pixel we store the check
value, at any other pixel we store the bit itself. the coordinate transform
is bijective even with arbitrary prescribed check values. -/

namespace Raster

abbrev Grid := Nat → Nat → Bool

def Padded (w h : Nat) (g : Grid) : Prop :=
  ∀ x y, w ≤ x ∨ h ≤ y → g x y = false

def check (g : Grid) (x y : Nat) : Bool :=
  g x y ^^ g (x+1) y ^^ g x (y+1) ^^ g (x+1) (y+1)

def Legal (w h a b : Nat) (g : Grid) : Prop :=
  ∀ x y, x+1 < w → y+1 < h → (x+a)%2 ≠ (y+b)%2 → check g x y = false

def FreeData (w h a b : Nat) (g : Grid) : Prop :=
  ∀ x y, x+1 < w → y+1 < h → (x+a)%2 ≠ (y+b)%2 → g (x+1) (y+1) = false

def encode (w h a b : Nat) (g : Grid) : Grid
  | 0, y => g 0 y
  | x+1, 0 => g (x+1) 0
  | x+1, y+1 =>
    if x+1 < w ∧ y+1 < h ∧ (x+a)%2 ≠ (y+b)%2 then check g x y
    else g (x+1) (y+1)

def decode (w h a b : Nat) (d : Grid) : Grid
  | 0, y => d 0 y
  | x+1, 0 => d (x+1) 0
  | x+1, y+1 =>
    if x+1 < w ∧ y+1 < h ∧ (x+a)%2 ≠ (y+b)%2 then
      decode w h a b d x y ^^ decode w h a b d (x+1) y ^^
        decode w h a b d x (y+1) ^^ d (x+1) (y+1)
    else d (x+1) (y+1)
termination_by x y => x + y

theorem decode_encode (w h a b : Nat) (g : Grid) :
    decode w h a b (encode w h a b g) = g := by
  funext x y
  induction x, y using decode.induct w h a b with
  | case1 y => rw [decode,encode]
  | case2 x => rw [decode,encode]
  | case3 x y H u v t =>
    rw [decode, ite_eq_left H, u, v, t, encode, ite_eq_left H]
    unfold check
    have B (a b c d : Bool) : ((a ^^ b ^^ c) ^^ (a ^^ b ^^ c ^^ d)) = d := cancel_left _ _
    exact B _ _ _ (g (x+1) (y+1))
  | case4 x y H => rw [decode, ite_eq_right H, encode, ite_eq_right H]

theorem encode_decode (w h a b : Nat) (d : Grid) :
    encode w h a b (decode w h a b d) = d := by
  funext x y
  cases x with
  | zero => rw [encode,decode]
  | succ x =>
    cases y with
    | zero => rw [encode,decode]
    | succ y =>
      rw [encode]
      split
      · rename_i H
        unfold check
        have E : decode w h a b d (x+1) (y+1) =
            (decode w h a b d x y ^^ decode w h a b d (x+1) y ^^
             decode w h a b d x (y+1) ^^ d (x+1) (y+1)) := by
          rw [decode, ite_eq_left H]
        rw [E]
        exact cancel_left _ _
      · rename_i H
        rw [decode, ite_eq_right H]

theorem legal_iff (w h a b : Nat) (g : Grid) :
    Legal w h a b g ↔ FreeData w h a b (encode w h a b g) := by
  constructor
  · intro H x y i j p
    rw [encode, ite_eq_left ⟨i,j,p⟩]
    exact H x y i j p
  · intro H x y i j p
    have C := H x y i j p
    rw [encode, ite_eq_left ⟨i,j,p⟩] at C
    exact C

theorem padded_iff (w h a b : Nat) (g : Grid) :
    Padded w h g ↔ Padded w h (encode w h a b g) := by
  have E (x y : Nat) (hi : w ≤ x ∨ h ≤ y) :
      encode w h a b g x y = g x y := by
    cases x with
    | zero => rfl
    | succ x =>
      cases y with
      | zero => rfl
      | succ y => rw [encode, ite_eq_right (by omega)]
  constructor
  · intro H x y hi
    rw [E _ _ hi]
    exact H x y hi
  · intro H x y hi
    rw [← E _ _ hi]
    exact H x y hi

theorem legal_coordinates (w h a b : Nat) (d : Grid) :
    (Padded w h (decode w h a b d) ∧ Legal w h a b (decode w h a b d)) ↔
    (Padded w h d ∧ FreeData w h a b d) := by
  rw [padded_iff w h a b, legal_iff, encode_decode]

/-- number of internal unconstrained pixels in a row, then in all rows. -/
def row (a b y : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => row a b y x + if (x+a)%2 = (y+b)%2 then 1 else 0

def interior (a b m : Nat) : Nat → Nat
  | 0 => 0
  | y+1 => interior a b m y + row a b y m

def evens (m a : Nat) := (m+1-a%2)/2
def odds (m a : Nat) := (m+a%2)/2

theorem row_count (a b y m : Nat) :
    row a b y m = if (y+b)%2 = 0 then evens m a else odds m a := by
  induction m with
  | zero =>
    rw [row]
    unfold evens odds
    split <;> omega
  | succ m ih =>
    rw [row, ih]
    unfold evens odds
    split <;> split <;> omega

theorem interior_count (a b m n : Nat) :
    interior a b m n = evens m a * evens n b + odds m a * odds n b := by
  induction n with
  | zero =>
    have H : evens 0 b = 0 := by unfold evens; omega
    have G : odds 0 b = 0 := by unfold odds; omega
    simp [interior,H,G]
  | succ n ih =>
    rw [interior, ih, row_count]
    split
    · have A : evens (n+1) b = evens n b + 1 := by unfold evens; omega
      have B : odds (n+1) b = odds n b := by unfold odds; omega
      rw [A,B,Nat.mul_add,Nat.mul_one]
      omega
    · have A : evens (n+1) b = evens n b := by unfold evens; omega
      have B : odds (n+1) b = odds n b + 1 := by unfold odds; omega
      rw [A,B,Nat.mul_add,Nat.mul_one]
      omega

def touching (w h a b : Nat) : Nat :=
  ((w+a%2+1)/2) * ((h+b%2+1)/2)

/-- width and height are m+1 and n+1. the top row and left column
are always free, accounting for the first m+n+1 bits. -/
theorem dimension (a b m n : Nat) :
    m+n+1 + interior a b m n =
    touching (m+1) (n+1) a b + touching (m+1) (n+1) (a+1) (b+1) - 1 := by
  have A (i j : Nat) : (i+1+j%2+1)/2 = odds i j + 1 := by unfold odds; omega
  have B (i j : Nat) : (i+1+(j+1)%2+1)/2 = evens i j + 1 := by unfold evens; omega
  have C (i j : Nat) : evens i j + odds i j = i := by unfold evens odds; omega
  rw [interior_count]
  unfold touching
  rw [A m a,A n b,B m a,B n b]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have := C m a
  have := C n b
  omega


/-! a second constructive description. each active tile label is indexed
by the tile origin plus (1,1), which keeps seam labels nonnegative. -/

def paint (a b : Nat) (label : Grid) : Grid := fun x y =>
  if (x+a)%2 = (y+b)%2 then label (x+1) (y+1) ^^ label x y
  else label (x+1) y ^^ label x (y+1)

theorem paint_legal (w h a b : Nat) (label : Grid) :
    Legal w h a b (paint a b label) := by
  intro x y _ _ m
  have l : (x+1+a)%2 = (y+b)%2 := by omega
  have r : (x+a)%2 = (y+1+b)%2 := by omega
  have s : (x+1+a)%2 ≠ (y+1+b)%2 := by omega
  simp only [check,paint,ite_eq_left l,ite_eq_left r,ite_eq_right m,ite_eq_right s]
  simp [Bool.xor_left_comm, Bool.xor_comm]

def labels (g : Grid) : Grid
  | 0, 0 => false
  | 0, 1 => false
  | 0, y+2 => g 0 (y+1) ^^ labels g 1 (y+1)
  | x+1, 0 => g x 0 ^^ labels g x 1
  | x+1, y+1 => g x y ^^ labels g x y
termination_by x y => 4*(x+y) + if y=0 then 2 else if x=0 then 1 else 0
decreasing_by
  all_goals simp_wf
  all_goals repeat first | omega | split

theorem recovered (w h a b : Nat) (g : Grid) (H : Legal w h a b g) (x y : Nat)
    (hx : x < w) (hy : y < h) : paint a b (labels g) x y = g x y := by
  by_cases same : (x+a)%2 = (y+b)%2
  · rw [paint, ite_eq_left same, labels]
    simp
  cases x with
  | zero =>
    cases y with
    | zero => simp [paint,labels]
    | succ y =>
      rw [paint,ite_eq_right same]
      have E : labels g 0 (y+2) = (g 0 (y+1) ^^ labels g 1 (y+1)) := by rw [labels]
      rw [E]
      exact cancel ..
  | succ x =>
    cases y with
    | zero =>
      rw [paint, ite_eq_right same, labels]
      simp
    | succ y =>
      have d : (x+a)%2 ≠ (y+b)%2 := by omega
      have J := paint_legal w h a b (labels g) x y hx hy d
      unfold check at J
      rw [recovered w h a b g H x y (by omega) (by omega),
          recovered w h a b g H (x+1) y hx (by omega),
          recovered w h a b g H x (y+1) (by omega) hy] at J
      have K := H x y hx hy d
      unfold check at K
      exact Bool.xor_right_inj.mp (J.trans K.symm)
termination_by x+y

theorem tile_span_iff (w h a b : Nat) (g : Grid) :
    Legal w h a b g ↔ ∃ label : Grid, ∀ x y, x < w → y < h → paint a b label x y = g x y := by
  constructor
  · intro H
    exact ⟨labels g, recovered w h a b g H⟩
  · rintro ⟨l,H⟩ x y u v m
    have K := paint_legal w h a b l x y u v m
    unfold check at K
    rw [H x y (by omega) (by omega), H (x+1) y u (by omega),
        H x (y+1) (by omega) v, H (x+1) (y+1) u v] at K
    exact K
end Raster

/-! forward direction. before each layer the board may be replaced by any
board that agrees on the readout. this even allows nonperiodic edits. -/

theorem mixed_invariant {p r x y : Int} (g : Plane)
    (m : (x-p)%2 ≠ (y-r)%2) :
    parity (layer p r g) x y = parity g x y := by
  by_cases u : (x-p)%2 = 0
  · obtain ⟨a,b⟩ := anchor_zero u
    unfold parity layer
    simp only [a,b]
    rw [distribute]; simp
  · obtain ⟨a,b⟩ := anchor_zero (show (y-r)%2 = 0 by omega)
    unfold parity layer
    simp only [a,b]
    rw [distribute]; simp [Bool.xor_comm, Bool.xor_left_comm]

def Edited (w h : Nat) (p r : Int) (v : Nat → Plane) : Prop :=
  ∀ i : Nat, ∃ g : Plane, (∀ x y : Nat, x < w → y < h → g x y = v i x y) ∧
    v (i+1) = layer (p+i) (r+i) g

theorem conserved {w h : Nat} {p r : Int} {v : Nat → Plane} (e : Edited w h p r v)
    (x y : Nat) (u : x+1 < w) (s : y+1 < h) (m : ((x : Int)-p)%2 ≠ ((y : Int)-r)%2)
    (i : Nat) : parity (v i) x y = parity (v 0) x y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨g,G,B⟩ := e i
    rw [B,mixed_invariant g (by omega),← ih]
    unfold parity
    rw [show (x:Int)+1 = ↑(x+1) by omega, show (y:Int)+1 = ↑(y+1) by omega,
        G x y (by omega) (by omega), G (x+1) y u (by omega),
        G x (y+1) (by omega) s, G (x+1) (y+1) u s]

def difference (a b : Plane) : Raster.Grid := fun i j => a i j ^^ b i j

theorem changes_legal {w h : Nat} {p r : Int} {v v' : Nat → Plane}
    (e : Edited w h p r v) (e' : Edited w h p r v') (same : v 0 = v' 0) (L : Nat) :
    Raster.Legal w h (p%2).toNat (r%2).toNat (difference (v L) (v' L)) := by
  intro x y u s m
  have M : ((x : Int)-p)%2 ≠ ((y : Int)-r)%2 := by omega
  have E : parity (v L) x y = parity (v' L) x y := by
    rw [conserved e x y u s M, conserved e' x y u s M,same]
  unfold Raster.check difference
  simp only [Int.natCast_add,Int.natCast_one]
  unfold parity at E
  rw [distribute]
  exact (show ∀ a b : Bool, a = b → (a ^^ b) = false by intros; subst_vars; simp) _ _ E

/-! sharpness on a 10 by 10 torus, with a 4 by 8 rectangle and five layers.
at middle time 3 place a pair in one phase-zero tile. in phase one their
two tiles are distinct and both fit the one-cell inset. -/

def pair (x y : Int) : Bool := decide (x%10 = 1 ∧ (y%10 = 2 ∨ y%10 = 3))

theorem pair_middle : MiddleCondition 10 4 8 0 0 5 pair := by
  change Supported 10 4 8 pair ∧ Inset 10 4 8 2 (tiles 2 2 pair) ∧
    Inset 10 4 8 1 (tiles 3 3 pair)
  refine ⟨?_,?_,?_⟩
  · intro x y H
    simp [pair] at H
    exact ⟨⟨x/10, by omega⟩,⟨y/10, by omega⟩⟩
  · intro x y H
    unfold tiles at H
    split at H
    · rename_i m
      have E (i : Int) : pair i y = pair i (y+1) := by
        apply Bool.eq_iff_iff.mpr
        simp [pair]
        omega
      unfold parity at H
      rw [← E x,← E (x+1)] at H
      simp [Bool.xor_comm] at H
    · contradiction
  · intro x y H
    unfold tiles at H
    split at H
    · rename_i m
      have N : pair x y = true ∨ pair (x+1) y = true ∨
          pair x (y+1) = true ∨ pair (x+1) (y+1) = true := by
        unfold parity at H
        cases A : pair x y <;> cases B : pair (x+1) y <;>
          cases C : pair x (y+1) <;> cases D : pair (x+1) (y+1) <;>
          simp_all only [or_true, true_or, Bool.false_eq_true, Bool.false_xor]
      simp [pair] at N
      exact ⟨⟨x/10, by omega⟩,⟨y/10, by omega⟩⟩
    · contradiction

theorem sharp : ∃ v : Nat → Plane, evolves 0 0 v ∧ (∀ i, Periodic 10 (v i)) ∧
    Hidden 10 4 8 5 v ∧ v 3 ≠ v 4 := by
  have P : Periodic 10 pair := by
    intro x y
    simp [pair]
  obtain ⟨v,e,Q,M,H⟩ :=
    (middle_exists_iff (by decide) (by decide) (by decide) (by decide)
      (by decide) P).mp pair_middle
  refine ⟨v,e,Q,H,?_⟩
  change v 3 = pair at M
  rw [e 3,M]
  intro bad
  have impossible := congrFun (congrFun bad 1) 1
  exact (by decide : pair 1 1 ≠ layer 3 3 pair 1 1) impossible

theorem six {v : Nat → Plane} (e : evolves 0 0 v)
    (a : Hidden 10 4 8 6 v) : v 3 = v 4 := by
  have fixed := saturated (by decide) (by decide) (by decide) (by decide) e a
  exact (fixed 3 (by decide)).trans (fixed 4 (by decide)).symm

end OneBit.Rectangles
