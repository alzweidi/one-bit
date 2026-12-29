import OneBit.Geometry

/-!
the six values in the auxiliary comparison, interpreted as actual
triples of the wave on a torus. all coordinates here are unsigned.
-/
namespace OneBit.Near
open Wave Geometry Refine Closure

/-- an arbitrary age gives a window in the origin catalogue. -/
theorem origin_window (k t : Nat) (ht : (t : Int) < 2^k) :
    ∃ w ∈ origin k, Window w (2^k) 0 0 t := by
  induction k generalizing t with
  | zero =>
    have zero : t = 0 := by rw [Int.pow_zero] at ht; omega
    subst t
    exact ⟨start, by simp [origin], startWindow 0 0⟩
  | succ k ih =>
    rw [Int.pow_succ] at ht
    obtain ⟨w,hw,h⟩ := ih (t/2) (by omega)
    let d := 4 * (t%2)
    have hd : d < 8 := by unfold d; omega
    refine ⟨expand w d 2, ?_, ?_⟩
    · rw [origin, mem_unique, List.mem_flatMap]
      refine ⟨w,hw,?_⟩
      rcases show d = 0 ∨ d = 4 by unfold d; omega with a | a <;> simp [a]
    · have he := expandWindow w d _ _ _ _ h hd
      rw [show 2*(0:Int)+↑(d%2) = 0 by unfold d; omega,
          show 2*(0:Int)+↑(d/2%2) = 0 by unfold d; omega,
          show 2*(t/2)+d/4 = t by unfold d; omega] at he
      rw [Int.pow_succ, Int.mul_comm]
      exact he

private def next (l : List Nat) (b : Nat) : List Nat :=
  unique (l.flatMap fun w =>
    (digits.filter (fun d => d % 2 == b)).map (fun d => expand w d 2))

private theorem mem_next (l : List Nat) (b z : Nat) :
    z ∈ next l b ↔ ∃ w ∈ l, ∃ d < 8, d%2 = b ∧ expand w d 2 = z := by
  simp [next,digits,and_assoc]

private theorem aux_window (a b c w : Nat) (hw : w ∈ auxiliary [a,b,c]) :
    ∃ p : Point, p.x = 4*(a:Int) + 2*(b:Int) + c ∧
      0 ≤ p.y ∧ p.y < 8 ∧ (p.t:Int) < 8 ∧ Window w 8 p.x p.y p.t := by
  change w ∈ next (next (next [start] a) b) c at hw
  obtain ⟨v,hv,dc,hc,ec,rfl⟩ := (mem_next _ _ _).mp hw
  obtain ⟨u,hu,db,hb,eb,rfl⟩ := (mem_next _ _ _).mp hv
  obtain ⟨z,hz,da,ha,ea,rfl⟩ := (mem_next _ _ _).mp hu
  simp at hz
  subst z
  let p := child (child (child ⟨0,0,0⟩ da) db) dc
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · unfold p child
    dsimp only
    omega
  · simp only [p,child]; omega
  · simp only [p,child]; omega
  · simp only [p,child]; omega
  · exact expandWindow _ dc _ _ _ _
      (expandWindow _ db _ _ _ _ (expandWindow _ da _ _ _ _ (startWindow 0 0) ha) hb) hc

/-- the three constrained upper digits leave all lower digits free. -/
theorem shifted_window (k w : Nat) (hw : w ∈ shifted k) :
    ∃ p : Point, 3*2^k ≤ p.x ∧ p.x < 5*2^k ∧
      0 ≤ p.y ∧ p.y < 8*2^k ∧ (p.t:Int) < 8*2^k ∧ Window w (8*2^k) p.x p.y p.t := by
  induction k generalizing w with
  | zero =>
    rw [shifted, mem_unique, List.mem_append] at hw
    rcases hw with hw|hw <;> obtain ⟨p,hx,y,y',t,v⟩ := aux_window _ _ _ _ hw <;>
      refine ⟨p,?_,?_,y,y',t,v⟩ <;> simp at hx ⊢ <;> omega
  | succ k ih =>
    simp only [shifted, mem_unique, List.mem_flatMap, List.mem_map, digits, List.mem_range] at hw
    obtain ⟨v,hv,d,hd,rfl⟩ := hw
    obtain ⟨p,hx,hx',hy,hy',ht,vp⟩ := ih _ hv
    rw [Int.pow_succ]
    refine ⟨child p d,?_,?_,?_,?_,?_,?_⟩
    · simp only [child]; omega
    · simp only [child]; omega
    · simp only [child]; omega
    · simp only [child]; omega
    · simp only [child]; omega
    · rw [show 8*(2^k*2:Int) = 2*(8*2^k) by omega]
      exact expandWindow _ _ _ _ _ _ vp hd

private theorem pack_injective (a b : Triple) (h : pack a = pack b) : a = b := by
  rcases a with ⟨a,b₀,c⟩
  rcases b with ⟨d,e,f⟩
  cases a <;> cases b₀ <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first | rfl | contradiction

private theorem get_six (w i j : Nat) (hi : i < 2) (hj : j < 3) :
    get (restrictSix w) (4*j+i) = get w (4*j+i) := by
  have enabled : ((63 + 63 * 4096 + 63 * 4096 * 4096 : Nat) >>> (3*(4*j+i))) &&& 7 = 7 := by
    exact (by decide : ∀ a : Fin 2, ∀ b : Fin 3,
      ((63 + 63 * 4096 + 63 * 4096 * 4096 : Nat) >>> (3*(4*b.val+a.val))) &&& 7 = 7)
      ⟨i,hi⟩ ⟨j,hj⟩
  unfold restrictSix Closure.get
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc, enabled]

theorem six_agree {N : Int} {p : Point} {t w v : Nat}
    (hw : Window w N 0 0 t) (hv : Window v N p.x p.y p.t)
    (he : restrictSix v = restrictSix w) (a b : Int)
    (lo : -1 ≤ a) (hi : a ≤ 0) (bot : -1 ≤ b) (top : b ≤ 1) :
    triple N t a b = triple N p.t (p.x+a) (p.y+b) := by
  let i := (a+1).toNat
  let j := (b+1).toNat
  have l : i < 2 := by unfold i; omega
  have m : j < 3 := by unfold j; omega
  have e := congrArg (fun u => get u (4*j+i)) he.symm
  change Closure.get (restrictSix w) (4*j+i) = Closure.get (restrictSix v) (4*j+i) at e
  rw [get_six w i j l m, get_six v i j l m,
    hw i j (by omega) (by omega), hv i j (by omega) (by omega),
    show 0+(i:Int)-1 = a by unfold i; omega,
    show 0+(j:Int)-1 = b by unfold j; omega,
    show p.x+i-1 = p.x+a by unfold i; omega,
    show p.y+j-1 = p.y+b by unfold j; omega] at e
  exact pack_injective _ _ e

/-- one shifted centre and one new age work on the entire six-site rectangle. -/
theorem coarse (k t : Nat) (ht : (t : Int) < 8*2^(3+k)) :
    ∃ p : Point, 3*2^(3+k) ≤ p.x ∧ p.x < 5*2^(3+k) ∧
      0 ≤ p.y ∧ p.y < 8*2^(3+k) ∧ (p.t:Int) < 8*2^(3+k) ∧
      ∀ a b : Int, -1 ≤ a → a ≤ 0 → -1 ≤ b → b ≤ 1 →
        triple (8*2^(3+k)) t a b = triple (8*2^(3+k)) p.t (p.x+a) (p.y+b) := by
  have s : (2:Int)^(3+k+3) = 8*2^(3+k) := by
    rw [Int.pow_add _ (3+k) 3, Int.mul_comm, show (2:Int)^3 = 8 by decide]
  obtain ⟨w,hw,h⟩ := origin_window (3+k+3) t (s.symm ▸ ht)
  rw [s] at h
  obtain ⟨v,hv,he⟩ := matching_window k w hw
  obtain ⟨p,a,b,c,d,e,hv'⟩ := shifted_window _ v hv
  exact ⟨p,a,b,c,d,e,six_agree (p := p) h hv' he⟩

end OneBit.Near
