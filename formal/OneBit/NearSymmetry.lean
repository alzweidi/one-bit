import OneBit.NearLift

/-!
kernel symmetries act on offsets about zero. this keeps the readout
fixed even when the side length of the readout is odd.
-/
namespace OneBit.Near
open Wave Geometry General

private theorem invariant {g : Grid → Grid} {N : Int}
    (add : Additive g) (comm : ∀ u, g (H u) = H (g u))
    (seed : g (delta N) = delta N) (t : Nat) :
    g (A t (delta N)) = A t (delta N) ∧ g (F t (delta N)) = F t (delta N) ∧
    g (F (t+1) (delta N)) = F (t+1) (delta N) := by
  have f (k : Nat) : g (F k (delta N)) = F k (delta N) := by
    rw [Fcomm add comm, seed]
  refine ⟨?_,f t,f (t+1)⟩
  induction t with
  | zero => exact add.z
  | succ t ih => rw [A, add, ih, f]

private def mirror (u : Grid) : Grid := fun x y => u (-x) y
private def transpose (u : Grid) : Grid := fun x y => u y x

theorem triple_neg (N : Int) (t : Nat) (x y : Int) :
    triple N t (-x) y = triple N t x y := by
  have seed : mirror (delta N) = delta N := by
    funext i j
    simp only [mirror,delta,← Int.dvd_iff_emod_eq_zero, Int.dvd_neg]
  have comm (u : Grid) : mirror (H u) = H (mirror u) := by
    funext i j
    simp only [H, X, Y, mirror, show -(i+1) = -i-1 by omega,
      show -(i-1) = -i+1 by omega]
    exact Bool.xor_comm _ _
  obtain ⟨a,b,c⟩ := invariant (g := mirror) (fun _ _ => rfl) comm seed t
  change (mirror (A t (delta N)) x y, mirror (F t (delta N)) x y,
    mirror (F (t+1) (delta N)) x y) = _
  rw [a,b,c]; rfl

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

theorem triple_swap (N : Int) (t : Nat) (x y : Int) :
    triple N t y x = triple N t x y := by
  have seed : transpose (delta N) = delta N := by
    funext i j
    simp only [transpose,delta,and_comm]
  have comm (u : Grid) : transpose (H u) = H (transpose u) := by
    funext i j
    simp only [H, X, Y, transpose]
    ac_rfl
  obtain ⟨a,b,c⟩ := invariant (g := transpose) (fun _ _ => rfl) comm seed t
  change (transpose (A t (delta N)) x y, transpose (F t (delta N)) x y,
    transpose (F (t+1) (delta N)) x y) = _
  rw [a,b,c]; rfl

/-- offsets used by either of the two tile sums along one axis. -/
def samples (w x i : Int) : Prop := x-w/2 ≤ i ∧ i ≤ x+(w+1)/2+1

def agrees (q w h : Int) (p d : Point) : Prop :=
  ∀ i j, samples w p.x i → samples h p.y j →
    triple (4*q) p.t i j = triple (4*q) d.t (d.x+i) (d.y+j)

/-- the two admissible signs for the large displacement. -/
def band (q x : Int) : Prop :=
  (3*q ≤ 2*x ∧ 2*x ≤ 5*q) ∨ (3*q ≤ -2*x ∧ -2*x ≤ 5*q)

def ready (q : Int) (p d : Point) : Prop :=
  -4*q ≤ d.x ∧ d.x ≤ 4*q ∧ -4*q ≤ d.y ∧ d.y ≤ 4*q ∧
  (band q d.x ∨ band q d.y) ∧ (d.t:Int) < 4*q ∧ SamePhase p.t d

private theorem flip {N : Int} {s t : Nat} {x y i j : Int}
    (h : triple N s (-i) j = triple N t (x + -i) (y+j)) :
    triple N s i j = triple N t (-x+i) (y+j) := by
  rw [triple_neg, show x + -i = -(-x+i) by omega, triple_neg] at h
  exact h

private theorem exchange {N : Int} {s t : Nat} {x y i j : Int}
    (h : triple N s j i = triple N t (x+j) (y+i)) :
    triple N s i j = triple N t (y+i) (x+j) := by
  rw [triple_swap N s i j, triple_swap N t (y+i) (x+j)] at h
  exact h

/-- choose the displacement according to the side of the readout on which
the excluded source lies. the far corner of every pixel is covered. -/
theorem orient (q L w h : Int) (p d : Point)
    (m : Match (4*q) (2*L) p.t d) (ph : SamePhase p.t d)
    (wL : w ≤ 2*L) (hL : h ≤ 2*L) (near : ¬outside L p) (ext : exterior w h p) :
    ∃ z, ready q p z ∧ agrees q w h p z := by
  obtain ⟨a,b,c,e,f,g⟩ := m
  have r (i j : Int) (il : -(2*L) ≤ i) (ih : i ≤ 0)
      (jl : -(2*L) ≤ j) (jh : j ≤ 2*L) :
      triple (4*q) p.t i j = triple (4*q) d.t (d.x+i) (d.y+j) := by
    simpa only [field, Int.zero_add] using g i j il ih jl jh
  unfold outside at near
  unfold SamePhase at ph
  rcases (ext_iff w h p).mp ext with edge | edge | edge | edge
  · refine ⟨d, ?_, ?_⟩
    · unfold ready SamePhase band; omega
    · intro i j hi hj
      unfold samples at hi hj
      exact r i j (by omega) (by omega) (by omega) (by omega)
  · refine ⟨⟨-d.x,d.y,d.t⟩, ?_, ?_⟩
    · simp only [ready,SamePhase,band]; omega
    · intro i j hi hj
      unfold samples at hi hj
      exact flip (r (-i) j (by omega) (by omega) (by omega) (by omega))
  · refine ⟨⟨d.y,d.x,d.t⟩, ?_, ?_⟩
    · simp only [ready,SamePhase,band]; omega
    · intro i j hi hj
      unfold samples at hi hj
      exact exchange (r j i (by omega) (by omega) (by omega) (by omega))
  · refine ⟨⟨d.y,-d.x,d.t⟩, ?_, ?_⟩
    · simp only [ready,SamePhase,band]; omega
    · intro i j hi hj
      unfold samples at hi hj
      exact exchange (flip (r (-j) i (by omega) (by omega) (by omega) (by omega)))

end OneBit.Near
