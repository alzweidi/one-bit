import OneBit.AsymptoticMasks

/-! recovering an exterior edit from its two extreme right corners. -/
namespace OneBit.Lower
open Wave

/-- modulo zero leaves an integer unchanged, giving just one lit site. -/
def pulse (x y : Int) : Grid := move x y (delta 0)

theorem pulse_at (x y u v : Int) :
    pulse x y u v = decide (u=x ∧ v=y) := by
  simp [pulse, move, delta, Int.sub_eq_zero]

theorem tick_congr {f g : Grid} {a b : Int} (p : Bool)
    (h : ∀ x y, a-1 ≤ x → x ≤ a+1 → b-1 ≤ y → y ≤ b+1 → f x y = g x y) :
    tick p f a b = tick p g a b := by
  simp (disch := omega) only [tick, plus, spread, emit, tile, h]

theorem quiet {f : Grid} {a b : Int} (p : Bool)
    (h : ∀ x y, a-1 ≤ x → x ≤ a+1 → b-1 ≤ y → y ≤ b+1 → f x y = false) :
    tick p f a b = false := by
  rw [tick_congr (g := Z) p h]
  simp [tick, plus, spread, emit, tile, Z]

theorem east {a b : Int} {p : Bool} (ha : odd a = p) (hb : odd b = p) (g : Grid) :
    tick p g (a+1) b = (g (a+1) b ^^ tile g a b) := by
  cases p <;> simp_all [tick, plus, spread, emit]

theorem southeast {a b : Int} {p : Bool} (ha : odd a = p) (hb : odd b = p) (g : Grid) :
    tick p g (a+1) (b+1) = (g (a+1) (b+1) ^^ tile g a b) := by
  cases p <;> simp_all [tick, plus, spread, emit]

/-- support bound and the two lit corners in the rightmost column. -/
structure Edge (g : Grid) (r lo hi : Int) : Prop where
  blank : ∀ a b, (r < a ∨ b < lo ∨ hi < b) → g a b = false
  top : g r lo = true
  bot : g r hi = true

theorem first {x y : Int} {p : Bool} (hx : odd x = p) (hy : odd y = p) :
    Edge (tick p (pulse x y)) (x+1) y (y+1) := by
  have e : emit p (pulse x y) = pulse x y := by
    have t := emitSingle p 0 x y
    simpa [pulse, corner, hx, hy] using t
  constructor
  · intro a b h
    rw [tick, e]
    have z (u v : Int) (hu : a-1 ≤ u ∧ u ≤ a) (hv : b-1 ≤ v ∧ v ≤ b) :
        pulse x y u v = false := by
      rw [pulse_at, decide_eq_false_iff_not]
      omega
    simp (disch := omega) [plus, spread, z]
  · rw [east hx hy]
    simp [tile, pulse_at, show x+1 ≠ x by omega, show y+1 ≠ y by omega]
  · rw [southeast hx hy]
    simp [tile, pulse_at, show x+1 ≠ x by omega, show y+1 ≠ y by omega]

theorem step {g : Grid} {r lo hi : Int} {p : Bool} (edge : Edge g r lo hi)
    (hr : odd r = p) (hl : odd (lo-1) = p) (hh : odd hi = p) :
    Edge (tick p g) (r+1) (lo-1) (hi+1) := by
  constructor
  · intro a b h
    apply quiet
    intro x y x₁ x₂ y₁ y₂
    exact edge.blank _ _ (by omega)
  · rw [east hr hl]
    simp (disch := omega) [tile, edge.top, edge.blank]
  · rw [southeast hr hh]
    simp (disch := omega) [tile, edge.bot, edge.blank]

theorem phase_add {x : Int} {p : Bool} (hx : odd x = p) (j : Nat) :
    odd (x+j) = phase p j := by
  induction j with
  | zero => simpa
  | succ j ih => simp [← Int.add_assoc, phase, ih]

theorem phase_sub {x : Int} {p : Bool} (hx : odd x = p) (j : Nat) :
    odd (x-j) = phase p j := by
  induction j with
  | zero => simpa
  | succ j ih => simp [← Int.sub_sub, phase, ih]

theorem corners {x y : Int} {p : Bool} (hx : odd x = p) (hy : odd y = p)
    (t : Nat) (ht : 0 < t) :
    Edge (board p (pulse x y) t) (x+t) (y-t+1) (y+t) := by
  induction t with
  | zero => omega
  | succ j ih =>
    cases Nat.eq_zero_or_pos j with
    | inl h => subst j; simpa [board, phase] using first hx hy
    | inr h =>
      have top : odd (y-j+1-1) = phase p j := by simpa using phase_sub hy j
      have s := step (ih h) (phase_add hx j) top (phase_add hy j)
      rw [board, Int.natCast_succ, ← Int.add_assoc, ← Int.add_assoc,
        show y-(↑j+1)+1 = y-↑j+1-1 by omega]
      exact s

theorem local_congr {f g : Grid} {a b : Int} (p : Bool) (t : Nat)
    (h : ∀ x y, a-t ≤ x → x ≤ a+t → b-t ≤ y → y ≤ b+t → f x y = g x y) :
    board p f t a b = board p g t a b := by
  induction t generalizing a b with
  | zero => exact h a b (by omega) (by omega) (by omega) (by omega)
  | succ t ih =>
    rw [board, board]
    apply tick_congr
    intro x y xa xb ya yb
    apply ih
    intro u v ua ub va vb
    apply h <;> omega

theorem mod_zero {N x : Int} (lo : -N < x) (hi : x < N) : x % N = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases a : x < 0
    · have e : (x+N) % N = 0 := by simp [h]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
      omega
    · rwa [Int.emod_eq_of_lt (by omega) hi] at h
  · rintro rfl
    simp

structure Event where
  x : Int
  y : Int
  t : Nat

def visible (a b s i j : Int) : Prop := a ≤ i ∧ i < a+s ∧ b ≤ j ∧ j < b+s

/-- the source lies to the left of the readout, with its eastern corners visible. -/
structure Selected (a b s : Int) (e : Event) : Prop where
  pos : 0 < e.t
  short : 2*(e.t:Int) ≤ s
  hx : odd e.x = odd e.t
  hy : odd e.y = odd e.t
  left : a-e.t ≤ e.x ∧ e.x < a
  rows : b+e.t-1 ≤ e.y ∧ e.y ≤ b+s-1-e.t

def field (N : Int) (e : Event) : Grid :=
  board (odd e.t) (move e.x e.y (delta N)) e.t

theorem no_wrap {a b s N i j : Int} {e : Event} (side : 2*s ≤ N)
    (h : Selected a b s e) (v : visible a b s i j) :
    field N e i j = board (odd e.t) (pulse e.x e.y) e.t i j := by
  apply local_congr
  intro x y xa xb ya yb
  obtain ⟨_,_,_,_,_,_⟩ := h
  unfold visible at v
  have hx : (x-e.x)%N = 0 ↔ x = e.x :=
    (mod_zero (by omega : -N < x-e.x) (by omega)).trans Int.sub_eq_zero
  have hy : (y-e.y)%N = 0 ↔ y = e.y :=
    (mod_zero (by omega : -N < y-e.y) (by omega)).trans Int.sub_eq_zero
  simp [pulse_at, move, delta, hx, hy]

theorem covers {a b s : Int} {e f : Event}
    (h : Selected a b s e) (k : Selected a b s f)
    (agree : ∀ x y, visible a b s x y →
      board (odd e.t) (pulse e.x e.y) e.t x y =
      board (odd f.t) (pulse f.x f.y) f.t x y) :
    e.x+e.t ≤ f.x+f.t ∧ f.y-f.t+1 ≤ e.y-e.t+1 ∧ e.y+e.t ≤ f.y+f.t := by
  have u := corners h.hx h.hy e.t h.pos
  have v := corners k.hx k.hy f.t k.pos
  obtain ⟨_,_,_,_,_,_⟩ := h
  have hi := u.top
  have lo := u.bot
  rw [agree _ _ (by unfold visible; omega)] at hi lo
  apply Classical.byContradiction
  intro bad
  by_cases hl : e.y+e.t > f.y+f.t
  · rw [v.blank _ _ (by omega)] at lo
    contradiction
  · rw [v.blank _ _ (by omega)] at hi
    contradiction

/-- recover age from the height, then the source from the column and rows. -/
theorem recover {a b s N : Int} {e f : Event} (side : 2*s ≤ N)
    (h : Selected a b s e) (k : Selected a b s f)
    (agree : ∀ x y, visible a b s x y → field N e x y = field N f x y) : e = f := by
  have same (x y) (hv : visible a b s x y) := (no_wrap side h hv).symm.trans
    ((agree x y hv).trans (no_wrap side k hv))
  have ab := covers h k same
  have ba := covers k h (fun x y v => (same x y v).symm)
  cases e; cases f
  simp only [Event.mk.injEq] at *
  omega

abbrev Choice := Nat × Nat × Nat

def within (k : Nat) (c : Choice) := c.1 < k ∧ c.2.1 < k ∧ c.2.2 < k

/-- each of the three indices has k choices. the remainders place the source
    at the north-west corner of a tile in its first active phase. -/
def pick (a b : Int) (k : Nat) (c : Choice) : Event :=
  let t := 2*k+c.1
  ⟨a-t+a%2+2*c.2.1,b+t+b%2+2*c.2.2,t⟩

theorem permitted {k : Nat} {a b s : Int} {c : Choice}
    (sk : 8*(k:Int) ≤ s) (hc : within k c) : Selected a b s (pick a b k c) := by
  unfold within at hc
  constructor
  · simp only [pick]; omega
  · simp only [pick]; omega
  · simp only [pick, odd]; congr 1; omega
  · simp only [pick, odd]; congr 1; omega
  · simp only [pick]; omega
  · simp only [pick]; omega

theorem pick_inj {a b : Int} {k : Nat} {c d : Choice}
    (e : pick a b k c = pick a b k d) : c = d := by
  rcases c with ⟨i,u,v⟩
  rcases d with ⟨j,x,y⟩
  simp only [pick, Event.mk.injEq, Prod.mk.injEq] at *
  omega

private def pairs {α β : Type} (l : List α) (r : List β) : List (α × β) :=
  l.flatMap fun x => r.map (x, ·)

private theorem pairs_length {α β : Type} (l : List α) (r : List β) :
    (pairs l r).length = l.length * r.length := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    rw [show pairs (x::l) r = r.map (x, ·) ++ pairs l r by simp [pairs]]
    simp [ih,Nat.add_mul,Nat.add_comm]

private theorem pairs_distinct {α β : Type} {l : List α} {r : List β}
    (a : l.Nodup) (b : r.Nodup) : (pairs l r).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp a
    rw [show pairs (x::l) r = r.map (x, ·) ++ pairs l r by simp [pairs]]
    refine List.nodup_append.mpr ⟨?_,ih hl,?_⟩
    · simp only [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (Prod.mk.inj e).2) b
    · intro z hz v hv e
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      subst v
      simp [pairs] at hv
      exact hx hv.1

def cube (k : Nat) : List Choice :=
  pairs (List.range k) (pairs (List.range k) (List.range k))

theorem cube_count (k : Nat) : (cube k).Nodup ∧ (cube k).length = k^3 ∧
    ∀ c, c ∈ cube k ↔ within k c := by
  refine ⟨pairs_distinct List.nodup_range (pairs_distinct List.nodup_range List.nodup_range),?_,?_⟩
  · simp [cube,pairs_length,Nat.pow_succ,Nat.mul_assoc]
  · rintro ⟨a,b,d⟩
    simp [cube,pairs,within]

open General

def picture (q s : Int) (e : Event) : Mask s s := fun x y => field (4*q) e x.val y.val

theorem picture_inj {q s : Int} {e f : Event} (fit : s ≤ 2*q)
    (he : Selected (-(s/2)) (-(s/2)) s e) (hf : Selected (-(s/2)) (-(s/2)) s f)
    (same : picture q s e = picture q s f) : e = f := by
  apply recover (N:=4*q) (by omega) he hf
  intro x y h
  unfold visible at h
  have u : inside s x := by unfold inside; omega
  have v : inside s y := by unfold inside; omega
  exact congrFun (congrFun same ⟨x,u⟩) ⟨y,v⟩

theorem exterior_hit {q s : Int} {e : Event} (fit : s ≤ 2*q)
    (he : Selected (-(s/2)) (-(s/2)) s e) (g : Grid) :
    positive q s s (exterior s s) g (picture q s e) := by
  obtain ⟨pos,short,_,_,left,rows⟩ := he
  refine ⟨⟨-e.x-1,-e.y-1,e.t⟩,?_,?_,?_,?_,pos,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · simp only [exterior, inside]
    omega
  · funext x y
    simp only [General.read, Readout.difference_eq, picture, field,
      show -(-e.x-1)-1 = e.x by omega, show -(-e.y-1)-1 = e.y by omega]

/-- any list covering the single exterior masks must contain these k³ outcomes. -/
theorem cubic {q s : Int} {k : Nat} (fit : s ≤ 2*q) (size : 8*(k:Int) ≤ s)
    (g : Grid) (ms : List (Mask s s))
    (covers_all : ∀ m, positive q s s (exterior s s) g m → m ∈ ms) :
    k^3 ≤ ms.length := by
  let ev := pick (-(s/2)) (-(s/2)) k
  let f := fun c => picture q s (ev c)
  obtain ⟨nd,len,mem⟩ := cube_count k
  have ok (c : Choice) (h : c ∈ cube k) : Selected (-(s/2)) (-(s/2)) s (ev c) :=
    permitted size ((mem c).mp h)
  have distinct : ((cube k).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {c d} hc hd ne eq =>
      ne (pick_inj (picture_inj fit (ok c hc) (ok d hd) eq))) nd
  have sub : (cube k).map f ⊆ ms := by
    intro m hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact covers_all _ (exterior_hit fit (ok c hc) g)
  simpa only [List.length_map,len] using distinct.length_le_of_subset sub

/-- theorem 6 transfers the lower bound to distant edits on every sufficiently
    large dyadic torus. this is the same catalogue as the cubic upper bound. -/
theorem stable_lower (s : Nat) :
    (s/8)^3 ≤ (masks (least s s) s s).length := by
  let b := 7+(least s s+1)
  have big : 128*radius s s ≤ (2:Int)^b :=
    (threshold b (least s s)).mpr (Nat.le_refl _)
  have small := radius_fits s s
  have fit : (s:Int) ≤ 2*((2:Int)^b/4) := by omega
  exact cubic fit (by omega) Z _ (fun m h => (((all_rectangles s s).2.2 b big Z m).2.mp h))

/-- integer form of the two-sided cubic growth bound. -/
theorem square_growth (s : Nat) (hs : 8 ≤ s) :
    let ms := masks (least s s) s s
    (s/8)^3 ≤ ms.length ∧ s^3 ≤ 15^3 * ms.length ∧ ms.length ≤ 1417*s^3 := by
  refine ⟨stable_lower s, ?_, ?_⟩
  · have lo := Nat.pow_le_pow_left (show s ≤ 15*(s/8) by omega) 3
    rw [Nat.mul_pow] at lo
    exact Nat.le_trans lo (Nat.mul_le_mul_left _ (stable_lower s))
  · exact Nat.le_trans (all_rectangles s s).2.1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Asymptotic.radius_le s (by omega)) 3))

end OneBit.Lower
