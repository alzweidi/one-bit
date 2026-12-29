import OneBit.RankTiles

/-! exact counting of the prohibited tiles at the two middle times. -/
namespace OneBit.Rank
open Rectangles

def runs (w p : Int) := ((w + p%2 + 1)/2).toNat
def starts (w p : Int) := (List.range (runs w p)).map fun i : Nat => (2*(i:Int)-p%2)

theorem starts_list (w p : Int) : Lists (touches w p) (starts w p) := by
  constructor
  · exact map_distinct _ List.nodup_range (by intro a _ b _ e; omega)
  · intro a
    simp only [starts,List.mem_map,List.mem_range,touches,runs]
    constructor
    · rintro ⟨i,h,rfl⟩; omega
    · intro h; exact ⟨((a+p%2)/2).toNat, by omega, by omega⟩

def origins (B : Box) (p r : Int) := cross (starts B.w p) (starts B.h r)
def both (B : Box) (p r : Int) := origins B p r ++ origins B (p+1) (r+1)

def b (B : Box) (p r : Int) := runs B.w p * runs B.h r

theorem origins_list (B : Box) (p r : Int) : Lists (Touch B p r) (origins B p r) := by
  refine ⟨cross_distinct (starts_list _ _).distinct (starts_list _ _).distinct,?_⟩
  rintro ⟨x,y⟩
  rw [origins,cross_mem,(starts_list _ _).mem,(starts_list _ _).mem]
  rfl

theorem origins_count (B : Box) (p r : Int) : (origins B p r).length = b B p r := by
  simp [origins,cross_length,starts,b]

theorem both_list (B : Box) (p r : Int) : Lists (AllTiles B p r) (both B p r) := by
  constructor
  · refine List.nodup_append.mpr ⟨(origins_list _ _ _).distinct,(origins_list _ _ _).distinct,?_⟩
    rintro x hx y hy e
    subst y
    exact no_both (((origins_list _ _ _).mem _).mp hx) (((origins_list _ _ _).mem _).mp hy)
  · intro s
    rw [both,List.mem_append,(origins_list _ _ _).mem,(origins_list _ _ _).mem]
    rfl

theorem both_count (B : Box) (p r : Int) :
    (both B p r).length = b B p r + b B (p+1) (r+1) := by
  rw [both,List.length_append,origins_count,origins_count]

def Fits (B : Box) (d : Nat) (s : Site) : Prop :=
  d ≤ s.1 ∧ s.1+2+d ≤ B.w ∧ d ≤ s.2 ∧ s.2+2+d ≤ B.h

instance (B : Box) (d : Nat) (s : Site) : Decidable (Fits B d s) := by
  unfold Fits; infer_instance

def Ban (B : Box) (p r : Int) (d : Nat) (s : Site) :=
  Touch B p r s ∧ ¬Fits B d s

def Blocked (B : Box) (p r : Int) (d e : Nat) (s : Site) :=
  Ban B p r d s ∨ Ban B (p+1) (r+1) e s

def whole (B : Box) (p r : Int) (d : Nat) :=
  (origins B p r).filter (fun s => decide (Fits B d s))
def c (B : Box) (p r : Int) (d : Nat) := (whole B p r d).length

def banned (B : Box) (p r : Int) (d : Nat) :=
  (origins B p r).filter (fun s => !decide (Fits B d s))

theorem ban_list (B : Box) (p r : Int) (d : Nat) :
    Lists (Ban B p r d) (banned B p r d) := by
  refine ⟨(origins_list _ _ _).distinct.filter _,?_⟩
  intro s
  simp [banned,Ban,(origins_list _ _ _).mem]

theorem block_list (B : Box) (p r : Int) (d e : Nat) :
    Lists (Blocked B p r d e) (banned B p r d ++ banned B (p+1) (r+1) e) := by
  refine ⟨List.nodup_append.mpr ⟨(ban_list _ _ _ _).distinct,(ban_list _ _ _ _).distinct,?_⟩,?_⟩
  · rintro x hx y hy rfl
    exact no_both ((((ban_list _ _ _ _).mem _).mp hx).1) ((((ban_list _ _ _ _).mem _).mp hy).1)
  · intro s
    rw [List.mem_append,(ban_list _ _ _ _).mem,(ban_list _ _ _ _).mem]
    rfl

theorem filter_len (l : List Site) (f : Site → Bool) :
    (l.filter f).length + (l.filter fun x => !f x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases q : f a <;> simp [q] <;> omega

theorem ban_count (B : Box) (p r : Int) (d : Nat) :
    (banned B p r d).length + c B p r d = b B p r := by
  unfold c whole banned
  rw [Nat.add_comm,filter_len,origins_count]

theorem ban_sub (B : Box) (p r : Int) (d : Nat) :
    ∀ s, Ban B p r d s → AllTiles B p r s :=
  fun _ h => Or.inl h.1

theorem block_sub (B : Box) (p r : Int) (d e : Nat) :
    ∀ s, Blocked B p r d e s → AllTiles B p r s := by
  rintro _ (u|u)
  · exact Or.inl u.1
  · exact Or.inr u.1

theorem one_count (B : Box) (p r : Int) (d : Nat) :
    Has (Paint B p r (Ban B p r d)) (2^(b B p r - c B p r d)) := by
  have h := touch_at (p+1) (r+1) (centre_inside B)
  rw [show b B p r - c B p r d = (banned B p r d).length by
    have := ban_count B p r d; omega]
  exact paint_count (ban_list _ _ _ _) (ban_sub B p r d)
    (Or.inr h) (fun z => no_both z.1 h)

def D (B : Box) (p r : Int) := b B p r + b B (p+1) (r+1) - 1

theorem D_count (B : Box) (p r : Int) :
    Has (Paint B p r (AllTiles B p r)) (2^D B p r) := by
  unfold D
  rw [←both_count]
  exact all_count (both_list ..)

theorem exact_count (B : Box) (p r : Int) (d e : Nat) :
    Has (Paint B p r (Blocked B p r d e))
      (2^(D B p r - (c B p r d + c B (p+1) (r+1) e - 1))) := by
  classical
  let l := banned B p r d ++ banned B (p+1) (r+1) e
  have h : Lists (Blocked B p r d e) l := block_list ..
  have t : l.length + (c B p r d + c B (p+1) (r+1) e) =
      b B p r + b B (p+1) (r+1) := by
    have := ban_count B p r d
    have := ban_count B (p+1) (r+1) e
    unfold l
    rw [List.length_append]
    omega
  by_cases same : Blocked B p r d e = AllTiles B p r
  · rw [same] at h ⊢
    have q := (h.same (both_list B p r)).length_eq
    rw [both_count] at q
    rw [show c B p r d + c B (p+1) (r+1) e - 1 = 0 by omega,Nat.sub_zero]
    exact D_count ..
  · have missing : ∃ s, AllTiles B p r s ∧ ¬Blocked B p r d e s := by
      apply Classical.byContradiction
      intro no
      exact same (funext fun s => propext ⟨block_sub _ _ _ _ _ s,
        fun H => Classical.byContradiction fun hn => no ⟨s,H,hn⟩⟩)
    obtain ⟨s,hs,hn⟩ := missing
    have pos : 0 < c B p r d + c B (p+1) (r+1) e := by
      have yes (p r : Int) (d : Nat) (u : Touch B p r s) (v : ¬Ban B p r d s) :
          0 < c B p r d := by
        apply List.length_pos_of_mem (a:=s)
        simp only [whole,List.mem_filter,(origins_list _ _ _).mem,decide_eq_true_eq]
        exact ⟨u,Classical.byContradiction fun h => v ⟨u,h⟩⟩
      rcases hs with a|a
      · have := yes _ _ d a (fun z => hn (Or.inl z)); omega
      · have := yes _ _ e a (fun z => hn (Or.inr z)); omega
    rw [show D B p r - (c B p r d + c B (p+1) (r+1) e - 1) = l.length by unfold D; omega]
    exact paint_count h (block_sub _ _ _ _ _) hs hn

end OneBit.Rank
