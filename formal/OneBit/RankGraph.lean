import OneBit.RankClosed

/-! a readout can have holes, several components or no observed sites.
each cell joins its two tile origins. set one label to zero per component. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)
open scoped Classical
noncomputable section
local infixl:65 " ⊞ " => plus
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def Vertex (A : Site → Prop) (p r : Int) (s : Site) :=
  ∃ x y, A (x,y) ∧ (s = base p r x y ∨ s = base (p+1) (r+1) x y)

inductive Path (A : Site → Prop) (p r : Int) : Site → Site → Prop where
  | refl (a : Site) : Path A p r a a
  | edge (x y : Int) (h : A (x,y)) :
      Path A p r (base p r x y) (base (p+1) (r+1) x y)
  | rev {a b} : Path A p r a b → Path A p r b a
  | join {a b c} : Path A p r a b → Path A p r b c → Path A p r a c

variable {A : Site → Prop} {p r : Int}

theorem left_vertex {x y : Int} (h : A (x,y)) (p r : Int) :
    Vertex A p r (base p r x y) := ⟨x,y,h,Or.inl rfl⟩
theorem right_vertex {x y : Int} (h : A (x,y)) (p r : Int) :
    Vertex A p r (base (p+1) (r+1) x y) := ⟨x,y,h,Or.inr rfl⟩

theorem vertex_iff {s t : Site} (h : Path A p r s t) :
    Vertex A p r s ↔ Vertex A p r t := by
  induction h with
  | refl => rfl
  | edge x y h => exact ⟨fun _ => right_vertex h p r,fun _ => left_vertex h p r⟩
  | rev h ih => exact ih.symm
  | join a b h k => exact h.trans k

def rep (A : Site → Prop) (p r : Int) (s : Site) :=
  Classical.epsilon (Path A p r s)

theorem rep_path (A : Site → Prop) (p r : Int) (s : Site) :
    Path A p r s (rep A p r s) := Classical.epsilon_spec ⟨_,Path.refl _⟩

theorem same_rep {s t : Site} (h : Path A p r s t) :
    rep A p r s = rep A p r t := by
  have e : Path A p r s = Path A p r t := funext fun x => propext
    ⟨fun a => Path.join h.rev a,fun a => Path.join h a⟩
  unfold rep; rw [e]

def Root (A : Site → Prop) (p r : Int) (s : Site) :=
  Vertex A p r s ∧ rep A p r s = s

def Free (A : Site → Prop) (p r : Int) (s : Site) :=
  Vertex A p r s ∧ rep A p r s ≠ s

theorem root_rep {s : Site} (h : Vertex A p r s) : Root A p r (rep A p r s) :=
  ⟨(vertex_iff (rep_path _ _ _ s)).mp h,(same_rep (rep_path _ _ _ s)).symm⟩

/-- each nonempty class of active vertices contains precisely one root. -/
theorem one_per_component {s : Site} (h : Vertex A p r s) :
    ∃ v, Root A p r v ∧ Path A p r s v ∧
      ∀ w, Root A p r w → Path A p r s w → w = v := by
  refine ⟨rep A p r s,root_rep h,rep_path _ _ _ s,?_⟩
  intro w hw k
  exact hw.2.symm.trans (same_rep k).symm

def vertices (B : Box) (A : Site → Prop) (p r : Int) :=
  (both B p r).filter (fun s => decide (Vertex A p r s))

def roots (B : Box) (A : Site → Prop) (p r : Int) :=
  (vertices B A p r).filter (fun s => decide (rep A p r s = s))

def freeLabels (B : Box) (A : Site → Prop) (p r : Int) :=
  (vertices B A p r).filter (fun s => !decide (rep A p r s = s))

theorem vertex_list {B : Box} (sub : ∀ s, A s → inside B s) (p r : Int) :
    Lists (Vertex A p r) (vertices B A p r) := by
  refine ⟨(both_list B p r).distinct.filter _,?_⟩
  intro s
  simp only [vertices,List.mem_filter,(both_list _ _ _).mem,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases h with ⟨x,y,u,rfl|rfl⟩
  · exact Or.inl (touch_at _ _ (sub _ u))
  · exact Or.inr (touch_at _ _ (sub _ u))

theorem root_list {B : Box} (sub : ∀ s, A s → inside B s) (p r : Int) :
    Lists (Root A p r) (roots B A p r) := by
  refine ⟨(vertex_list sub p r).distinct.filter _,?_⟩
  intro s
  simp [roots,Root,(vertex_list sub p r).mem]

theorem free_list {B : Box} (sub : ∀ s, A s → inside B s) (p r : Int) :
    Lists (Free A p r) (freeLabels B A p r) := by
  refine ⟨(vertex_list sub p r).distinct.filter _,?_⟩
  intro s
  simp [freeLabels,Free,(vertex_list sub p r).mem]

def mask (A : Site → Prop) (f : Plane) : Plane :=
  fun x y => if A (x,y) then f x y else false

def display (A : Site → Prop) (p r : Int) (f : Plane) : Plane :=
  mask A (first p r f ⊞ first (p+1) (r+1) f)

def SubsetImage (B : Box) (A : Site → Prop) (p r : Int) (L : Nat) (g : Plane) :=
  ∃ f, Reachable B p r L f ∧ mask A f = g

theorem display_at {x y : Int} (h : A (x,y)) (p r : Int) (f : Plane) :
    display A p r f x y = (atSite f (base p r x y) ^^ atSite f (base (p+1) (r+1) x y)) := by
  simp [display,mask,h,plus,first]

theorem along_path {f g : Plane} (e : display A p r f = display A p r g)
    {s t : Site} (h : Path A p r s t) :
    atSite (f ⊞ g) s = atSite (f ⊞ g) t := by
  induction h with
  | refl => rfl
  | edge x y a =>
    have H := congrFun (congrFun e x) y
    rw [display_at a,display_at a] at H
    exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d)
      by decide) _ _ _ _ H
  | rev u ih => exact ih.symm
  | join u v ih ik => exact ih.trans ik

theorem free_injective (A : Site → Prop) (p r : Int) :
    ∀ f, On (Free A p r) f → ∀ g, On (Free A p r) g →
       display A p r f = display A p r g → f = g := by
  intro f a g b e
  funext x y
  apply (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide)
  change atSite (f ⊞ g) (x,y) = false
  cases c : atSite (f ⊞ g) (x,y) with
  | false => rfl
  | true =>
    have z := on_add a b
    have m := (z _ _ c).1
    have d := along_path e (rep_path A p r (x,y))
    have r0 := root_rep m
    exact False.elim ((z _ _ (d.symm.trans c)).2 r0.2)

def pin (A : Site → Prop) (p r : Int) (f : Plane) : Plane :=
  fun x y => if Vertex A p r (x,y) then f x y ^^ atSite f (rep A p r (x,y)) else false

theorem pin_free (A : Site → Prop) (p r : Int) (f : Plane) : On (Free A p r) (pin A p r f) := by
  intro x y h
  unfold pin at h
  split at h
  · rename_i k
    refine ⟨k,?_⟩
    intro e
    simp [e,atSite] at h
  · contradiction

theorem pin_display (A : Site → Prop) (p r : Int) (f : Plane) :
    display A p r (pin A p r f) = display A p r f := by
  funext x y
  by_cases h : A (x,y)
  · rw [display_at h,display_at h]
    have q (s : Site) (k : Vertex A p r s) :
        atSite (pin A p r f) s = (atSite f s ^^ atSite f (rep A p r s)) := by
      rcases s with ⟨u,v⟩
      simp [atSite,pin,k]
    rw [q _ (left_vertex h _ _), q _ (right_vertex h _ _),same_rep (Path.edge _ _ h)]
    exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _
  · simp [display,mask,h]

theorem mask_draw {B : Box} (sub : ∀ s, A s → inside B s) (p r : Int) (f : Plane) :
    mask A (draw B p r f) = display A p r f := by
  funext x y
  by_cases h : A (x,y)
  · simp [mask,h,display,draw_at (sub _ h),plus]
  · simp [mask,h,display]

theorem subset_count (B : Box) (A : Site → Prop) (p r : Int) (L : Nat)
    (sub : ∀ s, A s → inside B s) (hL : min B.w B.h + 2 ≤ (L:Int)) :
    Has (SubsetImage B A p r L) (2^((vertices B A p r).length - (roots B A p r).length)) := by
  have card := filter_len (vertices B A p r) (fun s => decide (rep A p r s = s))
  change (roots B A p r).length + (freeLabels B A p r).length =
    (vertices B A p r).length at card
  rw [show (vertices B A p r).length - (roots B A p r).length =
    (freeLabels B A p r).length by omega]
  apply (words (free_list sub p r)).map (display A p r) (free_injective A p r)
  intro g
  simp only [SubsetImage,full_image _ _ _ _ hL,span_draw]
  constructor
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩
    exact ⟨pin A p r f,pin_free A p r f,(pin_display A p r f).trans (mask_draw sub p r f).symm⟩
  · rintro ⟨f,_,rfl⟩
    exact ⟨_,⟨f,rfl⟩,mask_draw sub _ _ f⟩

end
end OneBit.Rank
