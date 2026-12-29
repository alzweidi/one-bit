import OneBit.AsymptoticRank
import OneBit.AsymptoticMasks
import OneBit.GeneralFour

/-!
every allowed layer edit in the rank model is a sum of individual exterior
impulses. splitting layer edits in this way preserves the observed difference.
-/
namespace OneBit.Asymptotic
open Wave Geometry General Rank

def express (q s : Int) (u : Grid) (m : Mask s s) : Prop :=
  ∃ k, atMost combine blank (positive q s s (General.exterior s s) u) k m

def output (s : Int) (t : Nat) (g : Grid) : Mask s s :=
  fun a b => board (odd t) (shift s g) t a.val b.val

theorem output_zero (s : Int) (t : Nat) : output s t Z = blank := by
  have h : board (odd t) Z t = Z := by
    have r := linear (odd t) Z Z t
    rwa [zz,zz] at r
  funext a b
  exact congrFun (congrFun h a.val) b.val

theorem output_add (s : Int) (t : Nat) (f g : Grid) :
    output s t (plus f g) = combine (output s t f) (output s t g) := by
  funext a b
  exact congrFun (congrFun (linear (odd t) (shift s f) (shift s g) t) a.val) b.val

private theorem fold_add {s : Int} (l : List (Mask s s)) (m : Mask s s) :
    l.foldr combine m = combine (l.foldr combine blank) m := by
  induction l with
  | nil => exact (neutral m).symm
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    funext x y
    exact (Bool.xor_assoc _ _ _).symm

theorem express_zero (q s : Int) (u : Grid) : express q s u blank :=
  ⟨0,[],Nat.le_refl _,by simp,rfl⟩

theorem express_add {q s : Int} {u : Grid} {m n : Mask s s}
    (hm : express q s u m) (hn : express q s u n) : express q s u (combine m n) := by
  obtain ⟨_,a,_,ha,rfl⟩ := hm
  obtain ⟨_,b,_,hb,rfl⟩ := hn
  refine ⟨(a++b).length,a++b,Nat.le_refl _,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (ha _) (hb _)
  · rw [List.foldr_append,fold_add]

theorem express_one {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (u : Grid) (t : Nat) (ht : 0 < t)
    {x y : Int} (v : InBoard B (x,y)) (e : ¬Rank.inside B (x,y)) :
    express q s u (output s t (Rank.lift B (Rank.unit (x,y)))) := by
  have hx := v.1
  have hy := v.2
  simp only [between,side] at hx hy
  have hs : 1 ≤ s := w ▸ B.xpos
  have gap : s+2 ≤ 4*q := by rw [← side,← w]; exact B.xgap
  let p : Point := ⟨address q s x,address q s y,t⟩
  have ext : General.exterior s s p := by
    intro a
    exact e ⟨by rw [w]; exact address_inside hx a.1,
             by rw [h]; exact address_inside hy a.2⟩
  have yes : positive q s s (General.exterior s s) u (General.read q s s p u) := by
    obtain ⟨a,b⟩ := address_bounds hs gap hx
    obtain ⟨c,d⟩ := address_bounds hs gap hy
    exact ⟨p,a,b,c,d,ht,ext,rfl⟩
  refine ⟨1,[General.read q s s p u],Nat.le_refl _,?_,?_⟩
  · intro z hz; rwa [List.mem_singleton.mp hz]
  · rw [List.foldr_cons,List.foldr_nil]
    funext a b
    simp only [combine,blank,Bool.xor_false,General.read,Readout.difference_eq,output,
      shift_unit (s:=s) side v]
    rfl

theorem express_layer {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (u : Grid) (t : Nat) (ht : 0 < t)
    {f : Grid} (e : Rank.exterior B f) : express q s u (output s t f) := by
  let l := (sites B).filter fun z => f z.1 z.2
  let g : Grid := fun x y => decide ((x,y) ∈ l)
  have same : Rank.lift B g = f := by
    funext x y
    have v : InBoard B (x%B.n,y%B.n) := ⟨inMod _ _,inMod _ _⟩
    simp only [Rank.lift,g,l,List.mem_filter,(sites_list B).mem,v,true_and,
      per_mod e.1]
    cases f x y <;> rfl
  rw [← same]
  apply from_units l (fun z => express q s u (output s t (Rank.lift B z)))
  · change express q s u (output s t Z)
    rw [output_zero]
    exact express_zero _ _ _
  · intro a b ha hb
    change express q s u (output s t (plus (Rank.lift B a) (Rank.lift B b)))
    rw [output_add]
    exact express_add ha hb
  · rintro ⟨x,y⟩ e'
    obtain ⟨v,a⟩ := List.mem_filter.mp e'
    apply express_one side w h u t ht ((sites_list B).mem _ |>.mp v)
    intro cell
    have r := proj_at cell f
    rw [e.2] at r
    exact Bool.false_ne_true (r.trans a)
  · intro x y hg
    exact of_decide_eq_true hg

theorem output_layer (s : Int) (t : Nat) (g : Grid) :
    output s t (Rectangles.layer (s/2+↑(t+1)) (s/2+↑(t+1)) g) = output s (t+1) g := by
  funext a b
  unfold output
  rw [tick_shift]
  have r := GeneralFour.suffix (shift s g) (t+1) t (Nat.le_succ _)
  rw [show t+1-t = 1 by omega] at r
  exact congrFun (congrFun r a.val) b.val

theorem express_run {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (u : Grid) (t L : Nat)
    {d : Nat → Grid} (valid : control B d) :
    express q s u (output s t (run (s/2+↑(t+1)) (s/2+↑(t+1)) L d Z)) := by
  induction L generalizing t d with
  | zero =>
    rw [run,output_zero]
    exact express_zero _ _ _
  | succ i ih =>
    rw [run,output_layer,output_add,
      show s/2+↑(t+1)+1 = s/2+↑(t+1+1) by omega]
    exact express_add (ih (t+1) (shifted_control valid))
      (express_layer side w h u (t+1) (by omega) (valid 0))

theorem output_proj {B : Box} {s : Int} (w : B.w = s) (h : B.h = s) (g : Grid) :
    output s 0 (proj B g) = output s 0 g := by
  funext a b
  have x := a.property
  have y := b.property
  unfold General.inside at x y
  exact proj_at (B:=B) (x:=a.val+s/2) (y:=b.val+s/2) (by
    simp only [Rank.inside,between,w,h]
    omega) g

theorem output_inj {B : Box} {s : Int} (w : B.w = s) (h : B.h = s)
    {f g : Grid} (hf : Rect B f) (hg : Rect B g) (e : output s 0 f = output s 0 g) :
    f = g := by
  rw [← proj_fixed hf, ← proj_fixed hg]
  apply congrArg (Rank.lift B)
  funext x y
  unfold restrict
  split
  · rename_i z
    have eq := congrFun (congrFun e ⟨x-s/2, by unfold General.inside; omega⟩)
        ⟨y-s/2, by unfold General.inside; omega⟩
    simpa only [output,board,shift, Int.sub_add_cancel] using eq
  · rfl

theorem square_rank (B : Box) (p : Int) (s : Nat) (hw : B.w = s) (hh : B.h = s) :
    D B p p = squareDimension s := by
  unfold D b squareDimension
  rw [hw,hh,Nat.pow_two,Nat.pow_two]
  rcases show p%2 = 0 ∨ p%2 = 1 by omega with he|ho
  · rw [show runs s p = (s+1)/2 by unfold runs; omega,
        show runs s (p+1) = (s+2)/2 by unfold runs; omega]
  · rw [show runs s p = (s+2)/2 by unfold runs; omega,
        show runs s (p+1) = (s+1)/2 by unfold runs; omega, Nat.add_comm]

/-- the same projection sends all layer controls into the single-edit span. -/
theorem express_reachable {B : Box} {q s : Int} (side : B.n = 4*q)
    (w : B.w = s) (h : B.h = s) (u : Grid) (L : Nat) {f : Grid}
    (hf : Reachable B (s/2+1) (s/2+1) L f) : express q s u (output s 0 f) := by
  obtain ⟨d,v,rfl⟩ := hf
  rw [output_proj w h]
  exact express_run side w h u 0 L v

end OneBit.Asymptotic
