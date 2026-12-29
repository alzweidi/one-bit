import OneBit.Kernel

/-! finite sets of row indices use one bit per member. the only semantic
    assumption is that each index in the table passes the local check. -/
namespace OneBit.Table
open Closure

def collect (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => collect f n ||| f n

def bit (x : Nat) := 1 <<< x
def filterMap (n s : Nat) (f : Nat → Nat) :=
  collect (fun i => if s.testBit i then f i else 0) n

theorem hit (f : Nat → Nat) (n j : Nat) :
    (collect f n).testBit j = true ↔ ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h,v⟩|v)
      · exact ⟨i,by omega,v⟩
      · exact ⟨n,by omega,v⟩
    · rintro ⟨i,h,v⟩
      by_cases e : i = n
      · exact Or.inr (e ▸ v)
      · exact Or.inl ⟨i,by omega,v⟩

@[simp] theorem bit_iff (i j : Nat) : (bit i).testBit j = true ↔ j = i := by
  simp [bit,Nat.one_shiftLeft, Nat.testBit_two_pow,eq_comm]

theorem hitFilter (n s j : Nat) (f : Nat → Nat) :
    (filterMap n s f).testBit j = true ↔
      ∃ i < n, s.testBit i = true ∧ (f i).testBit j = true := by
  rw [filterMap,hit]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  cases h : s.testBit i <;> simp

def ordered (l : List Nat) := List.Pairwise (· < ·) l

theorem sorted (l : List Nat) : ordered (unique l) := by
  let d := (Std.HashSet.ofList l).toList
  have hd : d.Nodup := by
    have h : List.Pairwise (fun x y => (x == y) = false) d := Std.HashSet.distinct_toList
    exact h.imp (by simp)
  have hm : (unique l).Nodup := (List.mergeSort_perm d _).nodup_iff.mpr hd
  have ht : List.Pairwise (· ≤ ·) (unique l) := by
    have h := List.pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) d
    simpa [unique,d] using h
  exact (List.pairwise_and_iff.mpr ⟨ht,hm⟩).imp (by intro a b; simp; omega)

theorem same {l r : List Nat} (a : ordered l) (b : ordered r)
    (h : ∀ n, n ∈ l ↔ n ∈ r) : l = r := by
  have d : l.Nodup := List.Pairwise.imp (fun e => Nat.ne_of_lt e) a
  have e : r.Nodup := List.Pairwise.imp (fun f => Nat.ne_of_lt f) b
  exact ((List.perm_ext_iff_of_nodup d e).mpr h).eq_of_pairwise
    (fun x y _ _ _ _ => by omega) a b

theorem entry (ok : Valid 0 size) {i d : Nat} (hi : i < size) (hd : d < 8) :
    edge i d < size ∧ value (edge i d) = expand (value i) d 2 ∧
    pixel i d = readFour (value i) d ∧ pixel i d < 65536 := by
  have r := ok i (by omega) hi
  rw [row, Bool.and_eq_true] at r
  have q := holds r.2 d (by omega) hd
  simpa [check, and_assoc] using q

theorem increasing (ok : Valid 0 size) {i j : Nat} (h : i < j) (hj : j < size) :
    value i < value j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e := ok (j+1) (by omega) hj
    simp only [row, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at e
    have g : value j < value (j+1) := e.1.resolve_left (by omega)
    by_cases f : i = j
    · exact f.symm ▸ g
    exact Nat.lt_trans (ih (by omega) (by omega)) g

def tagged (i : Nat) := 8*value (i/8)+i%8
def decode (n : Nat) (v : Nat → Nat) (s : Nat) :=
  ((List.range n).filter s.testBit).map v

theorem mem_decode (n s x : Nat) (v : Nat → Nat) :
    x ∈ decode n v s ↔ ∃ i < n, s.testBit i = true ∧ v i = x := by
  simp [decode,and_assoc]

theorem order_decode {n : Nat} {v : Nat → Nat}
    (h : ∀ i j, i < j → j < n → v i < v j) (s : Nat) :
    ordered (decode n v s) := by
  rw [ordered,decode,List.pairwise_map]
  apply (List.pairwise_lt_range.filter s.testBit).imp_of_mem
  intro i j _ hj hi
  exact h i j hi (List.mem_range.mp (List.mem_filter.mp hj).1)

theorem order_tag (ok : Valid 0 size) (s : Nat) :
    ordered (decode (8*size) tagged s) := by
  apply order_decode
  intro i j h hj
  unfold tagged
  by_cases a : i/8 = j/8
  · rw [a]; omega
  have := increasing ok (i:=i/8) (j:=j/8) (by omega) (by omega)
  omega

theorem order_val (ok : Valid 0 size) (s : Nat) : ordered (decode size value s) :=
  order_decode (fun _ _ h j => increasing ok h j) s

end OneBit.Table
