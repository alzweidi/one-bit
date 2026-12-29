import OneBit.Checked
import OneBit.Frontiers
import OneBit.Physical

/-! the kernel checks each proposed frontier by taking its predecessor's
    exact image. adjacent equal frontiers can then support induction. -/
namespace OneBit.Table
open Closure

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def taggedRows := decode (8*size) tagged
def plainRows := decode size value

theorem first : levels 0 = taggedRows layer0 := by
  have h : seed = layer0 := by decide +kernel
  rw [levels,seed_eq checked,h]; rfl

theorem push {n s t : Nat} (h : levels n = taggedRows s) (e : advance s = t) :
    levels (n+1) = taggedRows t := by
  rw [levels,h,taggedRows,advance_eq checked,e]

theorem l1 : levels 1 = taggedRows layer1 := push first (by decide +kernel)
theorem l2 : levels 2 = taggedRows layer2 := push l1 (by decide +kernel)
theorem l3 : levels 3 = taggedRows layer3 := push l2 (by decide +kernel)
theorem l4 : levels 4 = taggedRows layer4 := push l3 (by decide +kernel)
theorem l5 : levels 5 = taggedRows layer5 := push l4 (by decide +kernel)
theorem l6 : levels 6 = taggedRows layer5 := push l5 (by decide +kernel)

def forget (s : Nat) := collect (fun i =>
  if ((s >>> (8*i)) &&& 255) == 0 then 0 else bit i) size

theorem forget_spec (s i : Nat) :
    (forget s).testBit i = true ↔ i < size ∧ ∃ j < 8, s.testBit (8*i+j) = true := by
  have aux (x : Nat) : ((s >>> (8*x)) &&& 255) = 0 ↔ ¬ ∃ j < 8, s.testBit (8*x+j) = true := by
    rw [Nat.eq_iff_testBit_eq]
    simp only [show 255 = Physical.ones 8 by decide, Nat.testBit_and, Nat.testBit_shiftRight,
      Physical.ones_bit,Nat.zero_testBit]
    constructor
    · rintro h ⟨j,hj,hb⟩
      have := h j
      simp [hj,hb] at this
    · intro h j
      by_cases hj : j < 8
      · have hf : s.testBit (8*x+j) = false := Bool.eq_false_iff.mpr (fun b => h ⟨_,hj,b⟩)
        simp [hj,hf]
      simp [hj]
  rw [forget,hit]
  constructor
  · rintro ⟨x,hx,h⟩
    split at h
    · simp at h
    · rename_i e
      rw [bit_iff] at h
      subst i
      simp only [beq_iff_eq,aux,Classical.not_not] at e
      exact ⟨hx,e⟩
  · rintro ⟨hi,h⟩
    exact ⟨i,hi,by simp [aux,h]⟩

theorem forgotten (s : Nat) :
    unique ((taggedRows s).map (· / 8)) = plainRows (forget s) := by
  apply same (sorted _) (order_val checked _)
  intro z
  simp only [unique,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
    List.contains_iff_mem,List.mem_map,taggedRows,mem_decode,forget_spec]
  constructor
  · rintro ⟨_,⟨i,hi,h,rfl⟩,rfl⟩
    refine ⟨i/8,by omega,⟨by omega,i%8,by omega,by rwa [show 8*(i/8)+i%8=i by omega]⟩,?_⟩
    unfold tagged; omega
  · rintro ⟨i,hi,⟨_,j,hj,h⟩,rfl⟩
    refine ⟨_,⟨8*i+j,by omega,h,rfl⟩,?_⟩
    unfold tagged; rw [show (8*i+j)/8=i by omega]; omega

theorem closure :
    levels 6 = levels 5 ∧ select 0 (levels 5) = select 1 (levels 5) ∧
    (select 0 (levels 5)).length = 1417 ∧ (allWindows 5).length = 1449 ∧
    (select 0 (levels 4)).length = 1369 := by
  have p0 := pick_eq checked layer5 0 (by decide)
  have p1 := pick_eq checked layer5 1 (by decide)
  have p4 := pick_eq checked layer4 0 (by decide)
  have h : pick layer5 0 = pick layer5 1 := by decide +kernel
  unfold allWindows
  rw [l6,l5,l4,forgotten]
  unfold taggedRows
  rw [p0,p1,p4,h]
  exact ⟨rfl,rfl,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem rendered {n s : Nat} (h : levels n = taggedRows s) (t : Nat) (ht : t < 8) :
    effects n t = bits (render (pick s t)) := by
  unfold effects
  rw [h,taggedRows,pick_eq checked s t ht,render_eq checked]

theorem counted {n s : Nat} (h : levels n = taggedRows s) (t : Nat) (ht : t < 8)
    (k : Nat) (e : Physical.count 16 (render (pick s t)) = k) : (effects n t).length = k := by
  rw [rendered h t ht,← e,Physical.count_spec]
  rfl

theorem early_counts :
    (effects 0 0).length = 129 ∧ (effects 0 1).length = 129 ∧
    (effects 1 0).length = 441 ∧ (effects 1 1).length = 607 ∧
    (effects 2 0).length = 1011 ∧ (effects 2 1).length = 1027 :=
  ⟨counted first 0 (by decide) 129 (by decide +kernel),
   counted first 1 (by decide) 129 (by decide +kernel),
   counted l1 0 (by decide) 441 (by decide +kernel),
   counted l1 1 (by decide) 607 (by decide +kernel),
   counted l2 0 (by decide) 1011 (by decide +kernel),
   counted l2 1 (by decide) 1027 (by decide +kernel)⟩

theorem direct : effects 3 0 = Physical.members (Physical.distant 6) := by
  have h : render (pick layer3 0) = Physical.distant 6 := by decide +kernel
  rw [rendered l3 0 (by decide), h]; rfl

theorem stable :
    effects 3 1 = effects 3 0 ∧ effects 4 0 = effects 3 0 ∧
    effects 4 1 = effects 3 0 ∧ effects 5 0 = effects 3 0 ∧
    (effects 3 0).length = 1147 := by
  have len : (effects 3 0).length = 1147 := by rw [direct]; exact Physical.cardinalities.1
  refine ⟨?_,?_,?_,?_,len⟩
  · rw [rendered l3 1 (by decide),rendered l3 0 (by decide)]
    exact congrArg bits (by decide +kernel)
  · rw [rendered l4 0 (by decide),rendered l3 0 (by decide)]
    exact congrArg bits (by decide +kernel)
  · rw [rendered l4 1 (by decide),rendered l3 0 (by decide)]
    exact congrArg bits (by decide +kernel)
  · rw [rendered l5 0 (by decide),rendered l3 0 (by decide)]
    exact congrArg bits (by decide +kernel)

end OneBit.Table
