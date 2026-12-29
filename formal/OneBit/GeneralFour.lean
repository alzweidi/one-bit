import OneBit.GeneralAge
import OneBit.Reach
import OneBit.Rectangles

/-! unrestricted positive ages and actual two-edit histories for the 4×4 readout. -/
namespace OneBit.GeneralFour
open Geometry Wave Readout Reach

/-- a legal event has a signed source representative and positive age. -/
def legal (q : Int) (tag : Nat) (p : Point) : Prop :=
  -2*q ≤ p.x ∧ p.x < 2*q ∧ -2*q ≤ p.y ∧ p.y < 2*q ∧ 0 < p.t ∧ region q p tag

def oneMask (q : Int) (u : Grid) (p : Point) : Nat :=
  raster (difference (4*q) p.x p.y p.t u)

def one (q : Int) (tag : Nat) (u : Grid) (m : Nat) : Prop :=
  ∃ p, legal q tag p ∧ oneMask q u p = m

theorem finite_iff (k tag : Nat) (u : Grid) (m : Nat) :
    one (quarter (3+k)) tag u m ↔ attained (quarter (3+k)) tag u m := by
  have e : 4 * quarter (3+k) = (2:Int)^(5+k+1) := by
    rw [(Reach.main k u).2.2.1, show 5+k+1 = 6+k by omega, Int.pow_add]
    rfl
  unfold one legal oneMask
  simp only [and_assoc]
  exact General.observed_iff raster (5+k) _ (fun p => region (quarter (3+k)) p tag)
    (fun _ _ => Iff.rfl) u m e

theorem single (k tag : Nat) (ht : tag ≤ 1) (u : Grid) (m : Nat) :
    one (quarter (3+k)) tag u m ↔ m ∈ catalogue :=
  (finite_iff k tag u m).trans (exact_set k tag ht u m)

theorem phase_add (p : Bool) (a b : Nat) :
    phase p (a+b) = phase (phase p a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, phase, ih, phase]

theorem split_time (p : Bool) (u : Grid) (a b : Nat) :
    board p u (a+b) = board (phase p a) (board p u a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, board, ih, phase_add, board]

theorem phase_at_edit (a b : Nat) (h : b ≤ a) :
    phase (odd a) (a-b) = odd b := by
  rw [phaseParity]
  unfold odd
  rcases show (a:Int)%2 = 0 ∨ (a:Int)%2 = 1 by omega with ha|ha <;>
    rcases show (b:Int)%2 = 0 ∨ (b:Int)%2 = 1 by omega with hb|hb <;>
    simp [ha,hb] <;> omega

theorem suffix (u : Grid) (a b : Nat) (h : b ≤ a) :
    board (odd b) (board (odd a) u (a-b)) b = board (odd a) u a := by
  rw [← phase_at_edit a b h, ← split_time, Nat.sub_add_cancel h]

def impulseAt (q : Int) (p : Point) := move (-p.x-1) (-p.y-1) (delta (4*q))

/-- the older edit is applied before the first segment, then the younger one
    before the common suffix. equal ages give a first segment of length zero. -/
def edited (q : Int) (u : Grid) (p r : Point) : Grid :=
  let atSecond := board (odd p.t) (plus u (impulseAt q p)) (p.t-r.t)
  board (odd r.t) (plus atSecond (impulseAt q r)) r.t

def joint (q : Int) (u : Grid) (p r : Point) : Grid :=
  plus (edited q u p r) (board (odd p.t) u p.t)

theorem superposition (q : Int) (u : Grid) (p r : Point) (order : r.t ≤ p.t) :
    joint q u p r = plus (difference (4*q) p.x p.y p.t u) (difference (4*q) r.x r.y r.t u) := by
  simp only [joint, edited, impulseAt]
  rw [linear, suffix _ _ _ order, linear, difference_eq, difference_eq,
    assoc (board (odd p.t) u p.t), cancel]

theorem joint_mask (q : Int) (u : Grid) (p r : Point) (order : r.t ≤ p.t) :
    raster (joint q u p r) = oneMask q u p ^^^ oneMask q u r := by
  rw [superposition q u p r order, raster_plus]
  rfl

/-- an actual edit schedule with up to two distinct legal space-time events. -/
inductive atMostTwo (q : Int) (tag : Nat) (u : Grid) : Nat → Prop
  | none : atMostTwo q tag u 0
  | one (p : Point) (hp : legal q tag p) : atMostTwo q tag u (oneMask q u p)
  | two (p r : Point) (hp : legal q tag p) (hr : legal q tag r)
      (ne : p ≠ r) (order : r.t ≤ p.t) : atMostTwo q tag u (raster (joint q u p r))

theorem pair_characterisation (k tag : Nat) (ht : tag ≤ 1) (u : Grid) (x : Nat)
    (hx : x < 65536) : Physical.admissible x = true ↔
      ∃ y, one (quarter (3+k)) tag u y ∧ one (quarter (3+k)) tag u (x ^^^ y) := by
  simp only [finite_iff]
  exact Reach.two k tag ht u x hx

theorem hit_zero (k tag : Nat) (ht : tag ≤ 1) (u : Grid) :
    one (quarter (3+k)) tag u 0 := by
  rw [single k tag ht]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), Physical.census64.2.2.1⟩

theorem ordered (q : Int) (tag : Nat) (u : Grid) (p r : Point)
    (hp : legal q tag p) (hr : legal q tag r) (ne : p ≠ r) :
    atMostTwo q tag u (oneMask q u p ^^^ oneMask q u r) := by
  rcases Nat.le_total r.t p.t with h|h
  · rw [← joint_mask q u p r h]
    exact .two p r hp hr ne h
  · rw [Nat.xor_comm, ← joint_mask q u r p h]
    exact .two r p hr hp (Ne.symm ne) h

theorem realise (q : Int) (tag : Nat) (u : Grid) (x : Nat)
    (h : ∃ y, one q tag u y ∧ one q tag u (x ^^^ y)) :
    atMostTwo q tag u x := by
  obtain ⟨y,⟨p,hp,ep⟩,⟨r,hr,er⟩⟩ := h
  by_cases e : p = r
  · subst r
    rw [ep] at er
    have z := congrArg (· ^^^ y) er
    simp [Nat.xor_assoc] at z
    rw [← z]
    exact .none
  · have h := ordered q tag u p r hp hr e
    rw [ep,er,Nat.xor_comm y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
    exact h

theorem necessary (q : Int) (tag : Nat) (u : Grid) (x : Nat) (z : one q tag u 0)
    (h : atMostTwo q tag u x) :
    ∃ y, one q tag u y ∧ one q tag u (x ^^^ y) := by
  cases h with
  | none => exact ⟨0,z,z⟩
  | one p hp =>
    refine ⟨0,z,p,hp,?_⟩
    rw [Nat.xor_zero]
  | two p r hp hr _ order =>
    refine ⟨oneMask q u r,⟨r,hr,rfl⟩,p,hp,?_⟩
    rw [joint_mask q u p r order, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem two (k tag : Nat) (ht : tag ≤ 1) (u : Grid) (x : Nat) (hx : x < 65536) :
    Physical.admissible x = true ↔ atMostTwo (quarter (3+k)) tag u x :=
  (pair_characterisation k tag ht u x hx).trans
    ⟨realise _ _ _ x, necessary _ _ _ x (hit_zero k tag ht u)⟩

theorem mask_bound (q : Int) (tag : Nat) (u : Grid) (x : Nat) (h : atMostTwo q tag u x) :
    x < 65536 := by
  cases h with
  | none => decide
  | one _ _ => exact raster_bound _
  | two _ _ _ _ _ _ => exact raster_bound _

theorem exact_two (k tag : Nat) (ht : tag ≤ 1) (u : Grid) (x : Nat) :
    atMostTwo (quarter (3+k)) tag u x ↔ x ∈ Physical.members Physical.allowed := by
  simp only [Physical.members, List.mem_filter, List.mem_range]
  constructor
  · intro h
    have hx := mask_bound _ _ _ _ h
    exact ⟨hx, (Physical.allowed_spec x hx).trans ((two k tag ht u x hx).mpr h)⟩
  · rintro ⟨hx,ha⟩
    exact (two k tag ht u x hx).mp ((Physical.allowed_spec x hx).symm.trans ha)

theorem needs_two (k tag : Nat) (ht : tag ≤ 1) (u : Grid) :
    ∃ x, x ≠ 0 ∧ ¬one (quarter (3+k)) tag u x ∧ atMostTwo (quarter (3+k)) tag u x := by
  apply Classical.byContradiction
  intro nope
  have sub : Physical.members Physical.allowed ⊆ catalogue := by
    intro x hx
    rw [← single k tag ht u x]
    by_cases e : x = 0
    · exact e.symm ▸ hit_zero k tag ht u
    · exact Classical.byContradiction fun h =>
        nope ⟨x,e,h,(exact_two k tag ht u x).mpr hx⟩
  have nd : (Physical.members Physical.allowed).Nodup := List.nodup_range.filter _
  have bad := nd.length_le_of_subset sub
  rw [Physical.cardinalities.2.2, exact_count.2] at bad
  omega

/-- the exact lists, for any initial grid and either choice of permitted sources.
    the second list uses a single edited history with up to two distinct events. -/
theorem main (k : Nat) (u : Grid) :
    4 * quarter (3+k) = 64 * (2:Int)^k ∧
    catalogue.Nodup ∧ catalogue.length = 1147 ∧
    (Physical.members Physical.allowed).Nodup ∧
    (Physical.members Physical.allowed).length = 4096 ∧
    ∀ tag ≤ 1, ∀ x,
      (one (quarter (3+k)) tag u x ↔ x ∈ catalogue) ∧
      (atMostTwo (quarter (3+k)) tag u x ↔ x ∈ Physical.members Physical.allowed) := by
  exact ⟨(Reach.main k u).2.2.1, exact_count.1, exact_count.2, List.nodup_range.filter _,
    Physical.cardinalities.2.2, fun tag ht x =>
      ⟨single k tag ht u x, exact_two k tag ht u x⟩⟩

/-- read the most significant bit first, as in the four-column raster fold. -/
def bits (x : Nat) : Rectangles.Raster.Grid := fun i j => x.testBit (15-(4*j+i))

theorem tests (x : Nat) :
    Physical.admissible x = true ↔ Rectangles.Raster.Legal 4 4 0 0 (bits x) := by
  simp [Physical.admissible]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ i j hi hj h
    rcases show (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨
        (i = 2 ∧ j = 1) by omega with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a
    · exact b
    · exact c
    · exact d
  · intro h
    exact ⟨⟨⟨h 1 0 (by decide) (by decide) (by decide),
              h 1 2 (by decide) (by decide) (by decide)⟩,
              h 0 1 (by decide) (by decide) (by decide)⟩,
              h 2 1 (by decide) (by decide) (by decide)⟩

/-- assigning a bit to each touching tile gives exactly the two-edit space. -/
theorem tile_span (k tag : Nat) (ht : tag ≤ 1) (u : Grid) (x : Nat) (hx : x < 65536) :
    atMostTwo (quarter (3+k)) tag u x ↔
      ∃ labels : Rectangles.Raster.Grid, ∀ i j, i < 4 → j < 4 →
        Rectangles.Raster.paint 0 0 labels i j = bits x i j := by
  rw [← Rectangles.Raster.tile_span_iff, ← tests, two k tag ht u x hx]

end OneBit.GeneralFour
