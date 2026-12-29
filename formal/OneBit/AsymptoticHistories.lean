import OneBit.AsymptoticSpan
import OneBit.GeneralHistory

/-!
the converse translation. each positive-age exterior edit has an
equivalent layer control within a single period. zero-age representatives
vanish on the readout. the rank count therefore counts the very same masks.
-/
namespace OneBit.Asymptotic
open Wave Geometry General Rank

def encoded (B : Box) (s : Int) (L : Nat) (m : Mask s s) : Prop :=
  ∃ f, Reachable B (s/2+1) (s/2+1) L f ∧ output s 0 f = m

theorem encoded_zero (B : Box) (s : Int) (L : Nat) : encoded B s L blank :=
  ⟨Z,(reach_space ..).zero,output_zero _ _⟩

theorem encoded_add {B : Box} {s : Int} {L : Nat} {m n : Mask s s}
    (hm : encoded B s L m) (hn : encoded B s L n) : encoded B s L (combine m n) := by
  obtain ⟨f,a,rfl⟩ := hm
  obtain ⟨g,b,rfl⟩ := hn
  exact ⟨plus f g,(reach_space ..).add _ _ a b,output_add _ _ _ _⟩

/-- put the whole field f at precisely age a within a run of length L. -/
theorem single_run {B : Box} {f : Grid} (ext : Rank.exterior B f)
    (s : Int) (t L a : Nat) (pos : 0 < a) (fit : a ≤ L) :
    ∃ d, control B d ∧
      output s t (run (s/2+↑(t+1)) (s/2+↑(t+1)) L d Z) = output s (t+a) f := by
  induction L generalizing t a with
  | zero => omega
  | succ L ih =>
    by_cases h : a = 1
    · subst a
      refine ⟨fun i => Nat.casesOn i f off, ?_, ?_⟩
      · intro i
        cases i with
        | zero => exact ext
        | succ i => exact no_edits B i
      · rw [run, output_layer]
        let r := s/2+↑(t+1)+1
        change output s (t+1) (plus (run r r L off Z) f) = _
        rw [run_zero,lz]
    · obtain ⟨d,v,e⟩ := ih (t+1) (a-1) (by omega) (by omega)
      refine ⟨fun i => Nat.casesOn i Z d, ?_, ?_⟩
      · intro i
        cases i with
        | zero => exact no_edits B 0
        | succ i => exact v i
      · rw [run, output_layer]
        let r := s/2+↑(t+1)+1
        change output s (t+1) (plus (run r r L d Z) Z) = _
        rw [rz, show r = s/2+↑(t+1+1) by unfold r; omega, e,
          show t+1+(a-1) = t+a by omega]

def unshift (s : Int) (g : Grid) : Grid := fun x y => g (x-s/2) (y-s/2)

theorem exterior_impulse {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (fit : s ≤ 2*q)
    {p : Point} (v : valid q p) (ext : General.exterior s s p) :
    Rank.exterior B (unshift s (GeneralFour.impulseAt q p)) := by
  constructor
  · intro x y
    have a := impulse_periodic (4*q) (-p.x-1) (-p.y-1)
    simp only [unshift,GeneralFour.impulseAt,side,
      show x+4*q-s/2 = x-s/2+4*q by omega,show y+4*q-s/2 = y-s/2+4*q by omega,
      a.1,a.2, and_self]
  · rw [← proj_zero B]
    apply congrArg (Rank.lift B)
    funext x y
    unfold restrict
    split
    · exact clears fit fit v ext (a:=x-s/2) (b:=y-s/2)
        (by unfold General.inside; omega) (by unfold General.inside; omega)
    · rfl

theorem encoded_one {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (fit : s ≤ 2*q)
    (u : Grid) (m : Mask s s) (one : attained q s s (General.exterior s s) u m) :
    encoded B s B.n.toNat m := by
  obtain ⟨p,v,ext,rfl⟩ := one
  by_cases ht : p.t = 0
  · have e : General.read q s s p u = blank := by
      funext a b
      unfold General.read
      rw [Readout.difference_eq,ht]
      exact clears fit fit v ext a.property b.property
    rw [e]
    exact encoded_zero _ _ _
  obtain ⟨d,hd,e⟩ := single_run (exterior_impulse side w h fit v ext) s 0 B.n.toNat p.t
    (by omega) (by unfold valid at v; omega)
  refine ⟨_,⟨d,hd,rfl⟩,?_⟩
  rw [output_proj w h]
  apply e.trans
  have eq : shift s (unshift s (GeneralFour.impulseAt q p)) = GeneralFour.impulseAt q p := by
    funext x y
    simp [shift,unshift]
  funext x y
  simp only [output,Nat.zero_add,eq,General.read,Readout.difference_eq]
  rfl

theorem encoded_iff {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (fit : s ≤ 2*q) (u : Grid)
    (period : ∀ x, positive q s s (General.exterior s s) u x →
      attained q s s (General.exterior s s) u x) (m : Mask s s) :
    express q s u m ↔ encoded B s B.n.toNat m := by
  constructor
  · rintro ⟨_,l,sz,all,rfl⟩
    clear sz
    induction l with
    | nil => exact encoded_zero _ _ _
    | cons x xs ih =>
      apply encoded_add
      · exact encoded_one side w h fit u x (period _ (all x (by simp)))
      · exact ih (fun y hy => all y (by simp [hy]))
  · rintro ⟨f,hf,rfl⟩
    exact express_reachable side w h u _ hf

/-- saturation in the layer-control model gives the exact size of
the unrestricted point-edit catalogue, without a counting approximation. -/
theorem express_count {B : Box} {q : Int} {s : Nat} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (fit : (s:Int) ≤ 2*q) (u : Grid)
    (period : ∀ x, positive q s s (General.exterior s s) u x →
      attained q s s (General.exterior s s) u x) :
    Has (express q s u) (2^squareDimension s) := by
  have gap := B.xgap
  have c := saturation_count B ((s:Int)/2+1) ((s:Int)/2+1) B.n.toNat (by omega)
  rw [square_rank B _ s w h] at c
  apply c.map (output s 0)
  · intro f hf g hg e
    exact output_inj w h (reach_sub _ _ _ _ _ hf) (reach_sub _ _ _ _ _ hg) e
  · exact encoded_iff side w h fit u period

def policy (q w h : Int) (r : Point → Prop) : Prop :=
  r = outside q ∨ r = General.exterior w h

theorem histories_iff (b k : Nat) (w h : Int) (u : Grid)
    (side : 128*radius w h ≤ 2^b) (r : Point → Prop)
    (hr : policy ((2:Int)^b/4) w h r) (m : Mask w h) :
    GeneralHistory.schedule ((2:Int)^b/4) w h r u k m ↔ m ∈ limited w h k := by
  rw [GeneralHistory.exact]
  rcases hr with rfl|rfl
  · exact (positive_masks b k w h u side m).1
  · exact (positive_masks b k w h u side m).2

theorem unrestricted (s b : Nat) (hs : 2 ≤ s) (side : 128*radius s s ≤ 2^b)
    (u : Grid) (r : Point → Prop) (hr : policy ((2:Int)^b/4) s s r) :
    Has (fun m => ∃ k, GeneralHistory.schedule ((2:Int)^b/4) s s r u k m)
      (2^squareDimension s) := by
  let q := (2:Int)^b/4
  have fit := radius_fits s s
  have size : (s:Int) ≤ 2*q := by unfold q; omega
  have gap : (s:Int)+2 ≤ 4*q := by omega
  let B : Box := ⟨4*q,s,s,by omega,gap,gap,by omega,by omega⟩
  have per (x : Mask s s) :
      positive q s s (General.exterior s s) u x → attained q s s (General.exterior s s) u x :=
    ((finite_ages s s).2.2 b side u x).2.mpr ∘ ((all_rectangles s s).2.2 b side u x).2.mp
  have eq : (fun m => ∃ k, GeneralHistory.schedule q s s r u k m) = express q s u := by
    funext m
    apply propext
    unfold express
    apply exists_congr
    intro k
    exact (histories_iff b k _ _ u side r hr m).trans (positive_masks b k _ _ u side m).2.symm
  rw [show (2:Int)^b/4 = q by rfl,eq]
  exact express_count (B:=B) rfl rfl rfl size u per

/-- exact counts for the two sets in the fraction. for a fixed rational
budget factor p/q below one, the fraction is eventually at most 2^(-J)
for every choice of J. both counts refer to actual chronological edits. -/
theorem histories (p q J : Nat) (hp : p < q) :
    ∃ S : Nat, ∀ s ≥ S, ∀ k ≤ edits p q s, ∀ b : Nat,
      128*radius s s ≤ 2^b → ∀ u : Grid, ∀ r : Point → Prop, policy ((2:Int)^b/4) s s r →
        Has (fun m => ∃ i, GeneralHistory.schedule ((2:Int)^b/4) s s r u i m)
          (2^squareDimension s) ∧
        Has (GeneralHistory.schedule ((2:Int)^b/4) s s r u k) (limited s s k).length ∧
        2^J * (limited s s k).length ≤ 2^squareDimension s := by
  obtain ⟨S,e⟩ := square_masks p q J hp
  refine ⟨max 2 S, ?_⟩
  intro s hs k hk b side u r hr
  obtain ⟨lo,hi⟩ := Nat.max_le.mp hs
  have z := e s hi k hk
  exact ⟨unrestricted s b lo side u r hr,
    ⟨limited s s k,⟨z.1,fun m => (histories_iff b k _ _ u side r hr m).symm⟩,rfl⟩,z.2.1⟩

/-- the explicit exponential bound on the fraction of reachable masks,
using counts of chronological histories modulo equality of their readouts. -/
theorem history_tail (p q s k b : Nat) (u : Grid) (r : Point → Prop)
    (hp : p < q) (hs : tailStart q 1417 ≤ s) (hk : k ≤ edits p q s)
    (side : 128*radius s s ≤ 2^b) (hr : policy ((2:Int)^b/4) s s r) :
    Has (fun m => ∃ i, GeneralHistory.schedule ((2:Int)^b/4) s s r u i m)
      (2^squareDimension s) ∧
    Has (GeneralHistory.schedule ((2:Int)^b/4) s s r u k) (limited s s k).length ∧
    2^(s^2/(8*q)) * (limited s s k).length ≤ 2^squareDimension s := by
  have lo := (Nat.max_le.mp hs).1
  have h : 2 ≤ s := by omega
  refine ⟨unrestricted s b h side u r hr,
    ⟨limited s s k,⟨limited_nodup _ _ _,fun m => (histories_iff b k _ _ u side r hr m).symm⟩,
      rfl⟩,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ (limited_size _ _ _))
  exact tail hp hs (cubic s h) hk (square_lower s)

end OneBit.Asymptotic
