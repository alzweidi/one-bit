import OneBit.RankPairing

/-! edits are unrestricted periodic masks which vanish on the readout.
the recursion counts back from the deadline, so d 0 enters the last layer. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus

def exterior (B : Box) (g : Plane) := Periodic B.n g ∧ proj B g = Z

def control (B : Box) (d : Nat → Plane) := ∀ i, exterior B (d i)

def run : Int → Int → Nat → (Nat → Plane) → Plane → Plane
  | _,_,0,_,g => g
  | p,r,i+1,d,g => layer p r (run (p+1) (r+1) i (fun k => d (k+1)) g ⊞ d 0)

def Reachable (B : Box) (p r : Int) (L : Nat) (f : Plane) :=
  ∃ d, control B d ∧ proj B (run p r L d Z) = f

def off : Nat → Plane := fun _ => Z
theorem no_edits (B : Box) : control B off :=
  fun _ => ⟨per_zero _,proj_zero _⟩

theorem shifted_control {B : Box} {d : Nat → Plane} (h : control B d) :
    control B (fun i => d (i+1)) := fun _ => h _

theorem run_per {B : Box} {d : Nat → Plane} (h : control B d) (p r : Int) (L : Nat)
    {g : Plane} (u : Periodic B.n g) : Periodic B.n (run p r L d g) := by
  induction L generalizing p r d with
  | zero => exact u
  | succ i ih =>
    rw [run]
    exact periodic_layer B.even (per_add (ih (shifted_control h) _ _) (h 0).1) _ _

theorem run_add (p r : Int) (L : Nat) (d e : Nat → Plane) (f g : Plane) :
    run p r L (fun i => d i ⊞ e i) (f ⊞ g) = run p r L d f ⊞ run p r L e g := by
  induction L generalizing p r d e with
  | zero => rfl
  | succ i ih =>
    simp only [run]
    rw [ih _ _ (fun k => d (k+1)) (fun k => e (k+1)),←layer_add]
    congr 1
    ac_rfl

theorem run_zero (p r : Int) (L : Nat) : run p r L off Z = Z := by
  induction L generalizing p r with
  | zero => rfl
  | succ i ih =>
    change layer p r (run (p+1) (r+1) i off Z ⊞ Z) = Z
    rw [ih,Wave.rz,layer_zero]

/-- the same space of differences is obtained from every starting board. -/
theorem background (B : Box) (p r : Int) (L : Nat) (d : Nat → Plane) (g : Plane) :
    proj B (run p r L d g ⊞ run p r L off g) = proj B (run p r L d Z) := by
  rw [←run_add,Wave.zz]
  simp only [off,Wave.rz]

theorem reach_space (B : Box) (p r : Int) (L : Nat) : Space (Reachable B p r L) := by
  constructor
  · exact ⟨off,no_edits _,by rw [run_zero,proj_zero]⟩
  · rintro _ _ ⟨d,h,rfl⟩ ⟨e,k,rfl⟩
    refine ⟨fun i => d i ⊞ e i, ?_,?_⟩
    · intro i
      exact ⟨per_add (h i).1 (k i).1,by rw [proj_add,(h i).2,(k i).2,Wave.zz]⟩
    · have q := run_add p r L d e Z Z
      rw [Wave.zz] at q
      rw [q,proj_add]

theorem reach_sub (B : Box) (p r : Int) (L : Nat) :
    ∀ f, Reachable B p r L f → Rect B f := by
  rintro _ ⟨_,_,rfl⟩
  exact proj_rect _ _

theorem support_iff {B : Box} {f : Plane} (h : Periodic B.n f) :
    Supported B.n B.w B.h f ↔ Annihilates (dot B) (exterior B) f := by
  constructor
  · intro u g hg
    rw [←dot_restrict (B:=B) ⟨h,u⟩,hg.2,dot_zero]
  · intro a
    have e : f = proj B f := by
      apply per_ext h (proj_rect B f).1
      intro x y _
      have z : exterior B (pulse B x y ⊞ proj B (pulse B x y)) :=
        ⟨per_add (lift_per _ _) (proj_rect _ _).1,
          by rw [proj_add,proj_fixed (proj_rect _ _),Wave.zz]⟩
      have u := a _ z
      rw [(form B).linear,dot_at h,←dot_proj,dot_at (proj_rect B f).1] at u
      exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ u
    rw [e]
    exact (proj_rect _ _).2

theorem trajectory_tail (p r : Int) (f : Plane) (i : Nat) :
    trajectory p r f (i+1) = trajectory (p+1) (r+1) (layer p r f) i := by
  induction i with
  | zero => simp [trajectory]
  | succ i ih =>
    rw [trajectory,trajectory.eq_2 (p+1)]
    rw [ih]
    congr 1 <;> omega

def Quiet (B : Box) (p r : Int) (L : Nat) (f : Plane) :=
  ∀ d, control B d → dot B f (run p r L d Z) = false

theorem split_quiet {B : Box} (p r : Int) (L : Nat)
    {f : Plane} (h : Periodic B.n f) :
    Quiet B p r (L+1) f ↔
      Supported B.n B.w B.h (layer p r f) ∧ Quiet B (p+1) (r+1) L (layer p r f) := by
  rw [support_iff (B:=B) (periodic_layer B.even h p r)]
  have split (d : Nat → Plane) (hd : control B d) :
      dot B f (run p r (L+1) d Z) =
      (dot B (layer p r f) (run (p+1) (r+1) L (fun i => d (i+1)) Z) ^^
       dot B (layer p r f) (d 0)) := by
    rw [run,adjoint h (per_add (run_per (shifted_control hd) _ _ _ (per_zero _)) (hd 0).1),
      (form _).linear]
  constructor
  · intro q
    have choose (u : Plane) (d : Nat → Plane) (hu : exterior B u) (hd : control B d) :
        (dot B (layer p r f) (run (p+1) (r+1) L d Z) ^^ dot B (layer p r f) u) = false := by
      let g : Nat → Plane := fun i => Nat.casesOn i u d
      have hg : control B g := by intro i; cases i; exact hu; exact hd _
      exact (split g hg).symm.trans (q g hg)
    constructor
    · intro u hu
      simpa only [run_zero,dot_zero,Bool.false_xor] using choose u off hu (no_edits _)
    · intro d hd
      simpa only [dot_zero,Bool.xor_false] using choose Z d ((no_edits _) 0) hd
  · rintro ⟨u,v⟩ d hd
    rw [split d hd,u _ (hd 0),v _ (shifted_control hd)]
    rfl

theorem quiet_iff {B : Box} (p r : Int) (L : Nat)
    {f : Plane} (h : Periodic B.n f) :
    Quiet B p r L f ↔ ∀ i, 1 ≤ i → i ≤ L → Supported B.n B.w B.h (trajectory p r f i) := by
  induction L generalizing p r f with
  | zero =>
    constructor
    · intro _ i a b; omega
    · intro _ d _; exact dot_zero _ _
  | succ L ih =>
    rw [split_quiet p r L h, ih _ _ (periodic_layer B.even h _ _)]
    constructor
    · rintro ⟨a,b⟩ (_|i) u v
      · omega
      · rw [trajectory_tail]
        cases i with
        | zero => exact a
        | succ i => exact b _ (by omega) (by omega)
    · intro a
      constructor
      · simpa [trajectory] using a 1 (by omega) (by omega)
      · intro i u v
        rw [←trajectory_tail]
        exact a _ (by omega) (by omega)

theorem dual_reach (B : Box) (p r : Int) (L : Nat) (f : Plane) :
    Dual (dot B) (Rect B) (Reachable B p r L) f ↔
      Periodic B.n f ∧ Hidden B.n B.w B.h L (trajectory p r f) := by
  constructor
  · rintro ⟨hf,h⟩
    have q : Quiet B p r L f := by
      intro d hd
      rw [←dot_restrict hf]
      exact h _ ⟨d,hd,rfl⟩
    refine ⟨hf.1,?_⟩
    rintro (_|i) hi
    · exact hf.2
    · exact (quiet_iff p r L hf.1).mp q _ (by omega) hi
  · rintro ⟨hf,h⟩
    have r0 : Rect B f := ⟨hf,h 0 (by omega)⟩
    have q := (quiet_iff (B:=B) p r L hf).mpr (fun i _ u => h i u)
    refine ⟨r0,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    rw [dot_restrict r0,q _ hd]

end OneBit.Rank
