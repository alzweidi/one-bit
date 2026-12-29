import OneBit.GeneralField

/-! a catalogue for observations on a rectangle of width and height at most twice
the scale. each refinement doubles the scale and appends the same three bits as
the physical source and time. -/
namespace OneBit.General
open Geometry Wave Closure

structure Frame where
  f : Field
  i : Int
  j : Int

/-- storing the corner bits is necessary only after the first refinement. -/
def Tracks (L q : Int) (p : Point) (z : Frame) : Prop :=
  RectEq (-L) (L+1) (-L) (L+1) z.f (field (4*q) p) ∧
  (1 < L → z.i = (1+p.x+p.t)%2 ∧ z.j = (1+p.y+p.t)%2)

def decode (n : Nat) : Triple := (n.testBit 0, n.testBit 1, n.testBit 2)

def seedFrame (w : Nat) : Frame :=
  ⟨fun i j => decode (Closure.get w (4*(j+1).toNat+(i+1).toNat)), 0, 0⟩

def refineFrame (z : Frame) (d : Nat) : Frame :=
  ⟨refineField z.f d, ↑(Refine.dx d), ↑(Refine.dy d)⟩

theorem decode_pack (t : Triple) : decode (Refine.pack t) = t := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem tracks_seed {q : Int} {p : Point} {w : Nat} (h : Holds q p w) :
    Tracks 1 q p (seedFrame (w/8)) := by
  constructor
  · intro i j il ih jl jh
    have a := h (i+1).toNat (j+1).toNat (by omega) (by omega)
    simp only [seedFrame, field, a, decode_pack]
    rw [show p.x+↑(i+1).toNat-1 = p.x+i by omega,
        show p.y+↑(j+1).toNat-1 = p.y+j by omega]
  · omega

theorem tracks_child {L q : Int} {p : Point} {z : Frame} {d : Nat}
    (h : Tracks L q p z) (hd : d < 8) :
    Tracks (2*L) (2*q) (child p d) (refineFrame z d) := by
  constructor
  · intro i j il ih jl jh
    rw [show 4*(2*q) = 2*(4*q) by omega, refine_eq _ _ _ hd]
    exact rect_refine d h.1 i j (by omega) (by omega) (by omega) (by omega)
  · intro _
    obtain ⟨_, _, a, b⟩ := Refine.lowCorrect d hd
    simp only [refineFrame, child]
    omega

/-- the list depends on depth alone. the fixed base is side 128. -/
def frames (n : Nat) : List Frame :=
  descendants (fun _ => refineFrame) n ((select 0 (levels 5)).map seedFrame)

theorem frames_length (n : Nat) : (frames n).length = 1417 * (2^n)^3 := by
  rw [frames, tree_size, List.length_map, certificate.2.2.1, ← Nat.pow_mul,
    Nat.mul_comm n 3, Nat.pow_mul]

theorem frames_base (k : Nat) (tag : Nat) (ht : tag ≤ 1) (z : Frame) :
    z ∈ frames 0 ↔
    ∃ w ∈ levels (5+k), w%8 = tag ∧ seedFrame (w/8) = z := by
  have e : select 0 (levels 5) = select tag (levels (5+k)) := by
    rw [fixed]
    rcases show tag = 0 ∨ tag = 1 by omega with rfl|rfl
    · rfl
    · exact certificate.2.1
  unfold frames
  rw [descendants, e]
  simp [select, List.map_map, and_assoc]

theorem frames_succ (n : Nat) (z : Frame) :
    z ∈ frames (n+1) ↔ ∃ a ∈ frames n, ∃ d < 8, refineFrame a d = z := by
  unfold frames
  rw [descendants]
  simp [digits]

/-- q is the quarter side. the spatial scale after n steps is 2^n. -/
def quarter (k n : Nat) : Int := 2^(5+k)*2^n

theorem quarter_succ (k n : Nat) : quarter k (n+1) = 2*quarter k n := by
  unfold quarter
  rw [Int.pow_succ _ n, ← Int.mul_assoc, Int.mul_comm _ 2]

theorem quarter_size (k n : Nat) : 2^n ≤ quarter k n := by
  have a : (1:Int) ≤ 2^(5+k) := Int.pow_pos (by decide)
  simpa [quarter] using Int.mul_le_mul_of_nonneg_right a
    (Int.le_of_lt (Int.pow_pos (m:=n) (by decide : (0:Int)<2)))

theorem side (k n : Nat) : 4*quarter k n = 128*(2:Int)^k*2^n := by
  unfold quarter
  rw [Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc]
  rfl

theorem outside_child (L : Int) (p : Point) (d : Nat) :
    outside (2*L) (child p d) ↔ outside L p := by
  simp only [outside, child]
  omega

theorem sound (k n : Nat) (z : Frame) (hz : z ∈ frames n) :
    ∃ p, valid (quarter k n) p ∧ outside (quarter k n) p ∧
      Tracks (2^n) (quarter k n) p z := by
  induction n generalizing z with
  | zero =>
    obtain ⟨w,hw,ht,rfl⟩ := (frames_base k 0 (by decide) z).mp hz
    obtain ⟨p,v,l,h⟩ := (good_levels (5+k)).1 w hw
    have far : outside (2^(5+k)) p := by
      unfold label outside at l
      unfold outside
      omega
    rw [quarter, Int.pow_zero, Int.mul_one]
    exact ⟨p, v, far, tracks_seed h⟩
  | succ n ih =>
    obtain ⟨a,ha,d,hd,rfl⟩ := (frames_succ n z).mp hz
    obtain ⟨p,v,far,h⟩ := ih a ha
    rw [quarter_succ, Int.pow_succ, Int.mul_comm _ 2]
    exact ⟨child p d, grow v hd, (outside_child _ _ _).mpr far, tracks_child h hd⟩

/-- completeness also covers the annulus between the scale and the distant zone.
    the base step uses equality of the two tagged sets. -/
theorem complete (k n : Nat) (p : Point) (vp : valid (quarter k n) p)
    (far : outside (2^n) p) :
    ∃ z ∈ frames n, Tracks (2^n) (quarter k n) p z := by
  induction n generalizing p with
  | zero =>
    rw [quarter, Int.pow_zero, Int.mul_one] at vp ⊢
    obtain ⟨w,hw,ht,h⟩ := (good_levels (5+k)).2 p vp 1
      (Or.inr (Or.inl ⟨rfl, far⟩))
    exact ⟨_, (frames_base k 1 (by decide) _).mpr ⟨w,hw,ht,rfl⟩, tracks_seed h⟩
  | succ n ih =>
    rw [quarter_succ] at vp ⊢
    rw [Int.pow_succ, Int.mul_comm _ 2] at far ⊢
    obtain ⟨a,d,va,hd,rfl⟩ := shrink vp
    obtain ⟨z,hz,h⟩ := ih a va ((outside_child _ _ _).mp far)
    exact ⟨_, (frames_succ _ _).mpr ⟨z,hz,d,hd,rfl⟩, tracks_child h hd⟩

/-! terminal observation. the fixed frame stores triples even where only one of
    the three bits is needed, so clipping to rectangles costs no extra states. -/

def patch (f : Field) (k : Triple → Bool) : Grid :=
  tile (fun a b => k (f a b))

def observe (w h : Int) (z : Frame) : Mask w h := fun a b =>
  patch z.f Prod.fst (a.val+z.i) (b.val+z.j) ^^
  patch z.f (fun c => c.1 ^^ c.2.1) (a.val+(1-z.i)) (b.val+(1-z.j))

theorem patch_eq {L : Int} {f g : Field}
    (e : RectEq (-L) (L+1) (-L) (L+1) f g) (k : Triple → Bool) (a b : Int)
    (ha : -L ≤ a ∧ a ≤ L) (hb : -L ≤ b ∧ b ≤ L) : patch f k a b = patch g k a b := by
  simp only [patch, tile]
  rw [e a b (by omega) (by omega) (by omega) (by omega),
      e (a+1) b (by omega) (by omega) (by omega) (by omega),
      e a (b+1) (by omega) (by omega) (by omega) (by omega),
      e (a+1) (b+1) (by omega) (by omega) (by omega) (by omega)]

theorem patch_field (N : Int) (p : Point) (k : Triple → Bool) (a b : Int) :
    patch (field N p) k a b =
      tile (fun x y => k (triple N p.t x y)) (p.x+a) (p.y+b) := by
  simp only [patch, field, tile, Int.add_assoc]

theorem observe_eq {L q w h : Int} {p : Point} {z : Frame} (u : Grid)
    (hl : 1 < L) (hq : L ≤ q) (ws : w ≤ 2*L) (hs : h ≤ 2*L)
    (v : valid q p) (ext : exterior w h p) (tr : Tracks L q p z) :
    observe w h z = read q w h p u := by
  funext a b
  have ha := a.property
  have hb := b.property
  have e := clears (by omega : w ≤ 2*q) (by omega : h ≤ 2*q) v ext ha hb
  have sideEq : 4*q = 2*(2*q) := by omega
  rw [sideEq] at e
  have r := pixel (2*q) p.x p.y a.val b.val p.t u e
  dsimp only at r
  rw [← sideEq, ← (tr.2 hl).1, ← (tr.2 hl).2] at r
  unfold inside at ha hb
  have ij := tr.2 hl
  unfold observe
  rw [patch_eq tr.1 _ _ _ (by omega) (by omega), patch_eq tr.1 _ _ _ (by omega) (by omega),
    patch_field, patch_field]
  simp only [Int.add_assoc] at r
  exact r.symm

/-- masks in the terminal list may coincide. -/
def catalogue (n : Nat) (w h : Int) : List (Mask w h) :=
  (frames (n+1)).map (observe w h)

theorem catalogue_length (n : Nat) (w h : Int) :
    (catalogue n w h).length = 1417 * (2^(n+1))^3 := by
  rw [catalogue, List.length_map, frames_length]

theorem scale (n : Nat) : (1:Int) < 2^(n+1) := by
  have : (0:Int) < 2^n := Int.pow_pos (by decide)
  rw [Int.pow_succ]
  omega

theorem sound_mask (k n : Nat) (w h : Int) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) (m : Mask w h)
    (hm : m ∈ catalogue n w h) :
    attained (quarter k (n+1)) w h (outside (quarter k (n+1))) u m := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  obtain ⟨p,v,far,tr⟩ := sound k _ z hz
  have hq := quarter_size k (n+1)
  have ext := distant_exterior (by omega : w ≤ 2*quarter k (n+1))
    (by omega : h ≤ 2*quarter k (n+1)) far
  exact ⟨p,v,far,(observe_eq u (scale n) hq ws hs v ext tr).symm⟩

theorem complete_mask (k n : Nat) (w h : Int) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) (p : Point)
    (vp : valid (quarter k (n+1)) p) (far : outside (2^(n+1)) p) :
    read (quarter k (n+1)) w h p u ∈ catalogue n w h := by
  obtain ⟨z,hz,tr⟩ := complete k (n+1) p vp far
  have ext := distant_exterior ws hs far
  exact List.mem_map.mpr ⟨z,hz,observe_eq u (scale n) (quarter_size k (n+1)) ws hs vp ext tr⟩

theorem replace (k n : Nat) (w h : Int) (p : Point) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) (vp : valid (2^(5+k)*2^(n+1)) p)
    (far : outside (2^(n+1)) p) :
    ∃ p', valid (2^(5+k)*2^(n+1)) p' ∧ outside (2^(5+k)*2^(n+1)) p' ∧
      read (2^(5+k)*2^(n+1)) w h p' u = read (2^(5+k)*2^(n+1)) w h p u :=
  sound_mask k n w h u ws hs _ (complete_mask k n w h u ws hs p vp far)

theorem exact_distant (k n : Nat) (w h : Int) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) (m : Mask w h) :
    attained (quarter k (n+1)) w h (outside (quarter k (n+1))) u m ↔
      m ∈ catalogue n w h := by
  refine ⟨?_, sound_mask k n w h u ws hs m⟩
  rintro ⟨p,v,far,rfl⟩
  have := quarter_size k (n+1)
  exact complete_mask k n w h u ws hs p v (by unfold outside at far ⊢; omega)

/-! equality on a rectangular mask is decidable by testing its finite coordinates. -/

def coord (w : Int) (i : Fin w.toNat) : {a : Int // inside w a} :=
  ⟨i.val-w/2, by unfold inside; have := i.isLt; omega⟩

theorem coord_surj {w : Int} (a : {x : Int // inside w x}) : ∃ i, coord w i = a := by
  have h := a.property
  unfold inside at h
  refine ⟨⟨(a.val+w/2).toNat, by omega⟩, ?_⟩
  apply Subtype.ext
  simp only [coord]
  omega

def maskEq (w h : Int) : DecidableEq (Mask w h) := fun a b =>
  decidable_of_iff (∀ i j, a (coord w i) (coord h j) = b (coord w i) (coord h j)) (by
    constructor
    · intro e
      funext x y
      obtain ⟨i,rfl⟩ := coord_surj x
      obtain ⟨j,rfl⟩ := coord_surj y
      exact e i j
    · rintro rfl _ _
      rfl)

def prune {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::l => if a ∈ l then prune l else a::prune l

theorem mem_prune {α : Type} [DecidableEq α] (x : α) (l : List α) :
    x ∈ prune l ↔ x ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [prune]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun p => p.elim (fun e => e.symm ▸ h) id⟩
    · rw [List.mem_cons, ih, List.mem_cons]

theorem nodup_prune {α : Type} [DecidableEq α] (l : List α) : (prune l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [prune]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by rwa [mem_prune], ih⟩

def masks (n : Nat) (w h : Int) : List (Mask w h) :=
  @prune _ (maskEq w h) (catalogue n w h)

theorem mem_masks (n : Nat) (w h : Int) (m : Mask w h) :
    m ∈ masks n w h ↔ m ∈ catalogue n w h :=
  @mem_prune _ (maskEq w h) m _

theorem main (k n : Nat) (w h : Int) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) :
    (masks n w h).Nodup ∧ (masks n w h).length ≤ 1417 * (2^(n+1))^3 ∧
    ∀ m, attained (quarter k (n+1)) w h (outside (quarter k (n+1))) u m ↔
      m ∈ masks n w h := by
  have nd : (masks n w h).Nodup := @nodup_prune _ (maskEq w h) _
  refine ⟨nd, ?_, fun m => (exact_distant k n w h u ws hs m).trans (mem_masks n w h m).symm⟩
  rw [← catalogue_length n w h]
  exact nd.length_le_of_subset (fun {m} hm => (mem_masks n w h m).mp hm)

end OneBit.General
