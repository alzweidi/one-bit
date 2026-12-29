import OneBit.Rectangles
import OneBit.Wave

/-! finite binary duality via a double character sum. listings give exact
cardinalities even for predicates on infinite types such as integer lifts. -/
namespace OneBit.Rank
open Rectangles
open Wave (plus Z)

local infixl:65 " ⊞ " => plus

structure Lists {α : Type} (P : α → Prop) (l : List α) : Prop where
  distinct : l.Nodup
  mem : ∀ a, a ∈ l ↔ P a

def Has {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, Lists P l ∧ l.length = n

theorem Lists.same {α : Type} {P : α → Prop} {l r : List α}
    (h : Lists P l) (k : Lists P r) : l.Perm r :=
  (List.perm_ext_iff_of_nodup h.distinct k.distinct).mpr (by intro a; rw [h.mem,k.mem])

theorem map_distinct {α β : Type} (f : α → β) {l : List α}
    (hd : l.Nodup) (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      have F := inj x (by simp [hx]) a (by simp) e
      exact ha (F ▸ hx)
    · exact ih hl (by intro x hx y hy; exact inj x (by simp [hx]) y (by simp [hy]))

theorem Lists.map {α β : Type} {P : α → Prop} {Q : β → Prop} {l : List α}
    (h : Lists P l) (f : α → β)
    (inj : ∀ a, P a → ∀ b, P b → f a = f b → a = b)
    (onto : ∀ b, Q b ↔ ∃ a, P a ∧ f a = b) : Lists Q (l.map f) := by
  constructor
  · exact map_distinct _ h.distinct (by simpa only [h.mem] using inj)
  · intro a
    simp only [List.mem_map, h.mem, onto]

theorem Has.map {α β : Type} {P : α → Prop} {Q : β → Prop} {m : Nat}
    (h : Has P m) (f : α → β)
    (inj : ∀ a, P a → ∀ b, P b → f a = f b → a = b)
    (onto : ∀ b, Q b ↔ ∃ a, P a ∧ f a = b) : Has Q m := by
  obtain ⟨l,h,rfl⟩ := h
  exact ⟨_,h.map f inj onto,List.length_map _⟩

theorem Lists.sub {α : Type} {P Q : α → Prop} {l : List α}
    (h : Lists P l) (sub : ∀ a, Q a → P a) : ∃ r, Lists Q r := by
  classical
  refine ⟨l.filter (fun a => decide (Q a)), h.distinct.filter _, ?_⟩
  intro a
  simp only [List.mem_filter, h.mem, decide_eq_true_eq]
  exact ⟨And.right,fun q => ⟨sub a q,q⟩⟩

def total {α : Type} (l : List α) (f : α → Int) : Int := (l.map f).sum

theorem total_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a = g a) : total l f = total l g :=
  congrArg List.sum (List.map_inj_left.mpr h)

theorem total_perm {α : Type} {l r : List α} (p : l.Perm r) (f : α → Int) :
    total l f = total r f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [total, List.map_cons, List.sum_cons] at *; rw [ih]
  | swap => simp only [total, List.map_cons, List.sum_cons]; omega
  | trans _ _ ia ib => exact ia.trans ib

theorem total_neg {α : Type} (l : List α) (f : α → Int) :
    total l (fun a => -f a) = -total l f := by
  induction l <;> simp only [total, List.map_cons, List.sum_cons,List.map_nil,List.sum_nil] at * <;> omega

theorem total_add {α : Type} (l : List α) (f g : α → Int) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l <;> simp only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at * <;> omega

theorem total_exchange {α β : Type} (l : List α) (r : List β) (f : α → β → Int) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil =>
    simp only [total,List.map_nil,List.sum_nil]
    induction r with
    | nil => rfl
    | cons b r ih => simp only [List.map_cons,List.sum_cons,Int.zero_add]; exact ih
  | cons a l ih =>
    change total r (f a) + total l (fun x => total r (f x)) =
      total r (fun b => f a b + total l (fun x => f x b))
    rw [ih,total_add r (f a)]

theorem total_const {α : Type} (l : List α) (v : Int) :
    total l (fun _ => v) = l.length * v := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change v + total l (fun _ => v) = _
    rw [ih,List.length_cons,Int.natCast_add,Int.add_mul]
    simp [Int.add_comm]

theorem total_zeros {α : Type} {l r : List α} (P : α → Prop)
    (f : α → Int) (c : Int) (h : l.Nodup) (k : Lists P r)
    (sub : ∀ a, P a → a ∈ l)
    (hf : ∀ a ∈ l, (P a → f a = c) ∧ (¬P a → f a = 0)) :
    total l f = r.length * c := by
  classical
  let b := fun a => decide (P a)
  have m : Lists P (l.filter b) := by
    refine ⟨h.filter _, ?_⟩
    intro a
    simp only [List.mem_filter,b,decide_eq_true_eq]
    exact ⟨And.right,fun u => ⟨sub a u,u⟩⟩
  rw [← (m.same k).length_eq]
  clear m sub h k
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have t := hf a (by simp)
    have e := ih (fun x hx => hf x (by simp [hx]))
    change f a + total l f = _
    by_cases A : P a
    · rw [t.1 A,e]
      simp [b,A,Int.add_mul,Int.add_comm]
    · rw [t.2 A,e]
      simp [b,A]

structure Space (P : Plane → Prop) : Prop where
  zero : P Z
  add : ∀ a b, P a → P b → P (a ⊞ b)

structure Form (d : Plane → Plane → Bool) : Prop where
  symm : ∀ a b, d a b = d b a
  linear : ∀ a b c, d a (b ⊞ c) = (d a b ^^ d a c)

def Annihilates (d : Plane → Plane → Bool) (P : Plane → Prop) (a : Plane) : Prop :=
  ∀ b, P b → d a b = false

def Dual (d : Plane → Plane → Bool) (U P : Plane → Prop) (a : Plane) : Prop :=
  U a ∧ Annihilates d P a

def sign (b : Bool) : Int := if b then -1 else 1

theorem cancel_total {P : Plane → Prop} {l : List Plane} {d : Plane → Plane → Bool}
    (D : Form d) (S : Space P) (H : Lists P l) (a : Plane) :
    (Annihilates d P a → total l (fun b => sign (d a b)) = l.length) ∧
    (¬Annihilates d P a → total l (fun b => sign (d a b)) = 0) := by
  constructor
  · intro h
    rw [total_congr (g:=fun _ => 1) (by
      intro b hb
      rw [h b ((H.mem b).mp hb)]
      rfl),total_const,Int.mul_one]
  · intro h
    have ex : ∃ v, P v ∧ d a v = true := by
      apply Classical.byContradiction
      intro no
      apply h
      intro v hv
      cases e : d a v with
      | false => rfl
      | true => exact False.elim (no ⟨v,hv,e⟩)
    obtain ⟨v,hv,hit⟩ := ex
    have q : Lists P (l.map (fun b => b ⊞ v)) := by
      apply H.map
      · intro x _ y _ e
        simpa using congrArg (fun b => b ⊞ v) e
      · intro b
        exact ⟨fun hb => ⟨b ⊞ v,S.add _ _ hb hv,Wave.cancel' _ _⟩,
          by rintro ⟨x,hx,rfl⟩; exact S.add _ _ hx hv⟩
    have e := total_perm (q.same H) (fun b => sign (d a b))
    unfold total at e
    rw [List.map_map] at e
    have E : (fun b => sign (d a b)) ∘ (fun b => b ⊞ v) = fun b => -sign (d a b) := by
      funext b
      simp only [Function.comp_apply,D.linear,hit]
      cases d a b <;> rfl
    rw [E] at e
    change total l (fun b => -sign (d a b)) = total l (fun b => sign (d a b)) at e
    rw [total_neg] at e
    omega

structure Arena (U : Plane → Prop) (d : Plane → Plane → Bool) : Prop where
  form : Form d
  space : Space U
  separate : ∀ a, U a → Annihilates d U a → a = Z
  listed : ∃ l, Lists U l

section
variable {U P Q : Plane → Prop} {d : Plane → Plane → Bool}
theorem dual_product {l r t : List Plane} (A : Arena U d) (s : Space P)
    (sub : ∀ a, P a → U a) (L : Lists U l) (R : Lists P r) (T : Lists (Dual d U P) t) :
    t.length * r.length = l.length := by
  have z : Lists (fun a => a = Z) [Z] := ⟨by simp, by simp⟩
  have left := total_zeros _ (fun a => total r (fun b => sign (d a b))) (↑r.length)
    L.distinct T (fun a h => (L.mem a).mpr h.1) (by
      intro a ha
      have u := (L.mem a).mp ha
      simp only [Dual,u,true_and]
      exact cancel_total A.form s R a)
  have right := total_zeros _ (fun b => total l (fun a => sign (d b a))) (↑l.length)
    R.distinct z (by intro a e; rw [e]; exact (R.mem _).mpr s.zero) (by
      intro a ha
      have b := cancel_total A.form A.space L a
      constructor
      · intro e
        apply b.1
        intro x _
        have e' := A.form.linear x Z Z
        simp only [Wave.lz, Bool.xor_self] at e'
        rw [e,A.form.symm]
        exact e'
      · intro e
        exact b.2 (fun h => e (A.separate a (sub a ((R.mem _).mp ha)) h)))
  have swap : total l (fun a => total r (fun b => sign (d a b))) =
      total r (fun b => total l (fun a => sign (d b a))) := by
    rw [total_exchange l r (fun a b => sign (d a b))]
    apply total_congr
    intro b _
    apply total_congr
    intro a _
    rw [A.form.symm a b]
  rw [left,right] at swap
  simp only [List.length_singleton,Int.natCast_one,Int.one_mul,← Int.natCast_mul] at swap
  omega

/-- an isomorphism of invisible tests suffices to compare the two image sizes. -/
theorem transfer {m : Nat} (A : Arena U d) (s : Space P) (t : Space Q)
    (sub : ∀ a, P a → U a) (sub' : ∀ a, Q a → U a)
    (f : Plane → Plane)
    (inj : ∀ a, Dual d U P a → ∀ b, Dual d U P b → f a = f b → a = b)
    (onto : ∀ b, Dual d U Q b ↔ ∃ a, Dual d U P a ∧ f a = b)
    (card : Has Q m) : Has P m := by
  obtain ⟨l,L⟩ := A.listed
  obtain ⟨r,R⟩ := L.sub sub
  obtain ⟨v,V⟩ := L.sub (Q:=Dual d U P) (fun _ h => h.1)
  obtain ⟨u,H,rfl⟩ := card
  have a := dual_product A s sub L R V
  have b := dual_product A t sub' L H (V.map _ inj onto)
  rw [List.length_map] at b
  have nonzero : 0 < l.length := List.length_pos_of_mem ((L.mem Z).mpr A.space.zero)
  have pos : 0 < v.length := by
    cases he : v.length with
    | zero => rw [he,Nat.zero_mul] at a; omega
    | succ => omega
  exact ⟨r,R,Nat.eq_of_mul_eq_mul_left pos (a.trans b.symm)⟩

theorem equivalent (A : Arena U d) (s : Space P) (t : Space Q)
    (sub : ∀ a, P a → U a) (sub' : ∀ a, Q a → U a)
    (inc : ∀ a, P a → Q a)
    (same : ∀ a, Dual d U P a ↔ Dual d U Q a) : ∀ a, Q a → P a := by
  obtain ⟨l,L⟩ := A.listed
  obtain ⟨q,H⟩ := L.sub sub'
  obtain ⟨p,F,h⟩ := transfer A s t sub sub' id
    (fun _ _ _ _ e => e) (by intro b; simp [←same]) ⟨_,H,rfl⟩
  classical
  have G : Lists P (q.filter (fun a => decide (P a))) := by
    refine ⟨H.distinct.filter _,?_⟩
    intro a
    simp only [List.mem_filter,H.mem,decide_eq_true_eq]
    exact ⟨And.right,fun g => ⟨inc a g,g⟩⟩
  have e := List.length_filter_eq_length_iff.mp ((G.same F).length_eq.trans h)
  intro a hq
  exact of_decide_eq_true (e a ((H.mem _).mpr hq))
end

abbrev Site := Int × Int
def On (P : Site → Prop) (f : Plane) := ∀ x y, f x y = true → P (x,y)
def atSite (f : Plane) (s : Site) : Bool := f s.1 s.2
def unit (s : Site) : Plane := fun x y => decide ((x,y) = s)

theorem unit_on {s : Site} {P : Site → Prop} (h : P s) : On P (unit s) := by
  intro x y t
  exact (of_decide_eq_true t : (x,y) = s).symm ▸ h

theorem on_add {P : Site → Prop} {f g : Plane} (a : On P f) (b : On P g) :
    On P (f ⊞ g) := by
  intro x y h
  cases e : f x y
  · exact b x y (by simpa [plus,e] using h)
  · exact a x y e

theorem words {P : Site → Prop} {l : List Site} (H : Lists P l) :
    Has (On P) (2^l.length) := by
  suffices aux : ∀ xs : List Site, xs.Nodup → Has (On (· ∈ xs)) (2^xs.length) by
    have e : (fun a => a ∈ l) = P := funext fun a => propext (H.mem _)
    simpa only [e] using aux l H.distinct
  intro xs hn
  induction xs with
  | nil =>
    refine ⟨[Z],⟨by simp,?_⟩,rfl⟩
    intro a
    simp only [List.mem_singleton]
    constructor
    · rintro rfl x y h; contradiction
    · intro h
      funext x y
      cases e : a x y with
      | false => rfl
      | true => exact False.elim (by simpa using h x y e)
  | cons s xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨l,L,h⟩ := ih ht
    let toggle := fun a => a ⊞ unit s
    have T : ∀ a, toggle (toggle a) = a := by intro a; simp [toggle]
    have atS (a : Plane) (u : a ∈ l) : a s.1 s.2 = false := by
      cases e : a s.1 s.2 with
      | false => rfl
      | true => exact False.elim (ha ((L.mem _).mp u _ _ e))
    refine ⟨l ++ l.map toggle, ⟨?_,?_⟩,by simp [h,Nat.pow_succ]; omega⟩
    · refine List.nodup_append.mpr ⟨L.distinct,map_distinct toggle L.distinct ?_,?_⟩
      · intro a _ b _ e
        rw [←T a,←T b,e]
      · intro a ha b hb e
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
        have u := atS a ha
        rw [e] at u
        simp [toggle,plus,unit,atS z hz] at u
    · intro a
      simp only [List.mem_append,List.mem_map,L.mem]
      have weak (v : Plane) (h : On (· ∈ xs) v) : On (· ∈ s::xs) v := by
        intro x y t
        exact List.mem_cons_of_mem _ (h x y t)
      constructor
      · rintro (z|⟨v,hv,rfl⟩)
        · exact weak _ z
        · exact on_add (weak _ hv) (unit_on (by simp))
      · intro z
        cases e : a s.1 s.2 with
        | false =>
          left
          intro x y u
          rcases List.mem_cons.mp (z x y u) with H|H
          · have D : x = s.1 ∧ y = s.2 := by subst s; simp
            simp [D,e] at u
          · exact H
        | true =>
          right
          refine ⟨toggle a,?_,T a⟩
          intro x y u
          by_cases k : (x,y) = s
          · subst s; simp [toggle,plus,unit,e] at u
          · have v : a x y = true := by simpa [toggle,plus,unit,k] using u
            exact (List.mem_cons.mp (z _ _ v)).resolve_left k

def cross (l r : List Int) : List Site := l.flatMap fun x => r.map (fun y => (x,y))

theorem cross_mem (l r : List Int) (x y : Int) :
    (x,y) ∈ cross l r ↔ x ∈ l ∧ y ∈ r := by simp [cross]

theorem cross_length (l r : List Int) :
    (cross l r).length = l.length * r.length := by
  induction l with
  | nil => simp [cross]
  | cons x l ih =>
    rw [show cross (x::l) r = r.map (fun y => (x,y)) ++ cross l r by simp [cross]]
    simp [ih,Nat.add_mul,Nat.add_comm]

theorem cross_distinct {l r : List Int} (a : l.Nodup) (b : r.Nodup) :
    (cross l r).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp a
    rw [show cross (x::l) r = r.map (fun y => (x,y)) ++ cross l r by simp [cross]]
    refine List.nodup_append.mpr ⟨map_distinct _ b ?_,ih hl,?_⟩
    · simp
    · intro z hz v hv e
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      subst v
      exact hx ((cross_mem ..).mp hv).1

end OneBit.Rank
