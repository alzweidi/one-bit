import OneBit.RankTorus

/-! pairing the edit map with its reversed trajectory. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
local infixl:65 " ⊞ " => plus
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def folded {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun s z => f s ^^ z) false

theorem folded_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : folded l f = folded l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (f x ^^ folded xs f) = (g x ^^ folded xs g)
    rw [h _ (by simp),ih (by intro a ha; exact h _ (by simp [ha]))]

theorem folded_false {α : Type} (l : List α) : folded l (fun _ => false) = false := by
  induction l <;> simp_all [folded]

theorem folded_one {s : Site} {l : List Site} (h : l.Nodup) (f : Site → Bool) :
    folded l (fun t => if t = s then f t else false) =
      if s ∈ l then f s else false := by
  induction l with
  | nil => simp [folded]
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    change ((if a = s then f a else false) ^^ folded l _) = _
    rw [ih v]
    by_cases e : a = s
    · subst a; simp [u]
    · simp [e,Ne.symm e]

theorem folded_add {α : Type} (l : List α) (f g : α → Bool) :
    folded l (fun s => f s ^^ g s) = (folded l f ^^ folded l g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ((f x ^^ g x) ^^ folded l _) = ((f x ^^ folded l f) ^^ (g x ^^ folded l g))
    rw [ih]; ac_rfl

theorem folded_perm {α : Type} {l r : List α} (h : l.Perm r) (f : α → Bool) :
    folded l f = folded r f := by
  induction h with
  | nil => rfl
  | cons a l ih => exact congrArg (fun b => f a ^^ b) ih
  | swap => simp only [folded,List.foldr_cons]; ac_rfl
  | trans _ _ h k => exact h.trans k

def dot (B : Box) (f g : Plane) : Bool :=
  folded (sites B) (fun s => atSite f s && atSite g s)

theorem form (B : Box) : Form (dot B) := by
  constructor
  · intro a b
    unfold dot
    apply folded_congr
    intro s _
    rw [Bool.and_comm]
  · intro a b c
    unfold dot
    simp only [atSite,plus,Bool.and_xor_distrib_left]
    exact folded_add _ (fun s : Site => a s.1 s.2 && b s.1 s.2)
      (fun s : Site => a s.1 s.2 && c s.1 s.2)

theorem dot_zero (B : Box) (f : Plane) : dot B f Z = false := by
  simpa only [dot,atSite,Z,Bool.and_false] using folded_false (sites B)

theorem dot_pulse {B : Box} {s : Site} (h : InBoard B s) (f : Plane) :
    dot B f (delta B s) = atSite f s := by
  unfold dot
  rw [folded_congr (g:=fun t => if t = s then atSite f t else false) (by
    intro t ht
    unfold delta
    rw [lift_eq ((sites_list _).mem t |>.mp ht)]
    simp only [atSite,unit]
    split <;> simp_all),folded_one (sites_list _).distinct]
  exact ite_eq_left ((sites_list _).mem _ |>.mpr h)

def pulse (B : Box) (x y : Int) := delta B (x%B.n,y%B.n)

theorem dot_at {B : Box} {f : Plane} (a : Periodic B.n f) (x y : Int) :
    dot B f (pulse B x y) = f x y := by
  rw [pulse,dot_pulse ⟨inMod _ _,inMod _ _⟩]
  exact per_mod a x y

theorem proj_add (B : Box) (f g : Plane) :
    proj B (f ⊞ g) = proj B f ⊞ proj B g := by
  funext x y
  simp only [proj,restrict,lift,plus]
  split <;> rfl

theorem proj_zero (B : Box) : proj B Z = Z := by
  funext x y
  simp [proj,restrict,lift,Z]

theorem dot_proj (B : Box) (f g : Plane) : dot B (proj B f) g = dot B f (proj B g) := by
  apply folded_congr
  intro s h
  unfold proj
  rw [lift_eq ((sites_list _).mem _ |>.mp h),lift_eq ((sites_list _).mem _ |>.mp h)]
  simp only [atSite,restrict]
  split <;> simp

theorem dot_restrict {B : Box} {f : Plane} (h : Rect B f) (g : Plane) :
    dot B f (proj B g) = dot B f g := by rw [←dot_proj,proj_fixed h]

theorem arena (B : Box) : Arena (Rect B) (dot B) := by
  obtain ⟨l,H,_⟩ := rect_count B
  refine ⟨form _, rect_space _,?_,l,H⟩
  intro a ha hz
  apply rect_ext ha (rect_space B).zero
  intro x y _
  have h := hz _ (proj_rect B (pulse B x y))
  rwa [dot_restrict ha,dot_at ha.1] at h

/-- moving to the other component of a pair is a periodic involution. -/
def partner (p x : Int) := if (x-p)%2=0 then x+1 else x-1

theorem partner_inv (p x : Int) : partner p (partner p x) = x := by
  unfold partner
  split <;> split <;> omega

theorem partner_mod (B : Box) (p x : Int) :
    partner p (x%B.n) % B.n = partner p x % B.n := by
  have z : (x%B.n)%2 = x%2 := Int.emod_emod_of_dvd _ (Int.dvd_of_emod_eq_zero B.even)
  have k : (x%B.n-p)%2 = (x-p)%2 := by omega
  unfold partner
  rw [k]
  split
  · rw [Int.add_emod (x%B.n),Int.emod_emod,←Int.add_emod]
  · rw [Int.sub_emod (x%B.n),Int.emod_emod,←Int.sub_emod]

def permute (B : Box) (u v : Int → Int) (s : Site) := (u s.1%B.n,v s.2%B.n)

theorem reindex (B : Box) (u v : Int → Int)
    (a : ∀ x, u (u x%B.n)%B.n = x%B.n)
    (b : ∀ y, v (v y%B.n)%B.n = y%B.n) :
    ((sites B).map (permute B u v)).Perm (sites B) := by
  have inv (s : Site) (h : InBoard B s) :
      permute B u v (permute B u v s) = s := by
    simp only [permute,a,b,Int.emod_eq_of_lt h.1.1 h.1.2,Int.emod_eq_of_lt h.2.1 h.2.2]
  have closed (s : Site) : InBoard B (permute B u v s) := ⟨inMod B _,inMod B _⟩
  refine Lists.same ((sites_list B).map _ ?_ ?_) (sites_list B)
  · intro x hx y hy e
    rw [←inv x hx,e,inv _ hy]
  · intro x
    exact ⟨fun hx => ⟨_,closed x,inv x hx⟩,by rintro ⟨s,_,rfl⟩; exact closed s⟩

def moved (u v : Int → Int) (f : Plane) : Plane := fun x y => f (u x) (v y)

theorem adj_move (B : Box) (u v : Int → Int)
    (a : ∀ x, u (u x%B.n)%B.n = x%B.n)
    (b : ∀ y, v (v y%B.n)%B.n = y%B.n)
    {f g : Plane} (hf : Periodic B.n f) (hg : Periodic B.n g) :
    dot B f (moved u v g) = dot B g (moved u v f) := by
  unfold dot
  rw [←folded_perm (reindex B u v a b) (fun s => atSite g s && atSite (moved u v f) s)]
  have map {α : Type} (l : List α) (e : α → Site) (k : Site → Bool) :
      folded (l.map e) k = folded l (fun x => k (e x)) := by
    simp only [folded,List.foldr_map]
  rw [map]
  apply folded_congr
  rintro ⟨x,y⟩ _
  simp only [atSite,permute,moved,per_mod hg]
  rw [←per_mod hf (u (u x%B.n)) (v (v y%B.n)),a,b,per_mod hf,Bool.and_comm]

theorem layer_as_move (p r : Int) (g : Plane) :
    layer p r g = moved (partner p) id g ⊞ moved id (partner r) g ⊞
      moved (partner p) (partner r) g := by
  funext x y
  simp only [layer,anchor,parity,plus,moved,partner,id]
  by_cases hx : (x-p)%2 = 0 <;> by_cases hy : (y-r)%2 = 0
  · simp [hx,hy]
  · have e : (y-r)%2 = 1 := by omega
    simp [hx,e,Bool.xor_comm,Bool.xor_left_comm]
  · have e : (x-p)%2 = 1 := by omega
    simp [e,hy,Bool.xor_comm,Bool.xor_left_comm]
  · have e : (x-p)%2 = 1 := by omega
    have d : (y-r)%2 = 1 := by omega
    simp [e,d,Bool.xor_comm,Bool.xor_left_comm]

theorem adjoint {B : Box} {f g : Plane} (a : Periodic B.n f) (b : Periodic B.n g)
    (p r : Int) : dot B f (layer p r g) = dot B (layer p r f) g := by
  have h (p x : Int) : partner p (partner p x%B.n)%B.n = x%B.n := by
    rw [partner_mod B,partner_inv]
  have k : ∀ x : Int, id (id x%B.n)%B.n = x%B.n := fun x => Int.emod_emod x _
  rw [(form B).symm (layer p r f),layer_as_move,layer_as_move]
  simp only [(form B).linear,adj_move B _ _ (h p) k a b,adj_move B _ _ k (h r) a b,
    adj_move B _ _ (h p) (h r) a b]

theorem layer_add (p r : Int) (f g : Plane) :
    layer p r (f ⊞ g) = layer p r f ⊞ layer p r g := by
  funext x y
  simp only [layer,parity,plus]
  ac_rfl

theorem layer_zero (p r : Int) : layer p r Z = Z := rfl

end OneBit.Rank
