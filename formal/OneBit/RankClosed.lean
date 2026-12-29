import OneBit.RankParity

/-! the arithmetic shortcut counts starts of whole tiles without constructing
any board or tile list. each axis is a progression of step two. -/
namespace OneBit.Rank
open Rectangles

def insideRuns (w p : Int) (d : Nat) :=
  ((w-2*d-(p-d)%2)/2).toNat

def insideStarts (w p : Int) (d : Nat) :=
  (List.range (insideRuns w p d)).map (fun i : Nat => d + (p-d)%2 + 2*(i:Int))

theorem inside_starts (w p : Int) (d : Nat) :
    Lists (fun x : Int => d ≤ x ∧ x+2+d ≤ w ∧ (x-p)%2=0) (insideStarts w p d) := by
  constructor
  · exact map_distinct _ List.nodup_range (by intro a _ b _ e; omega)
  · intro x
    simp only [insideStarts,List.mem_map,List.mem_range,insideRuns]
    constructor
    · rintro ⟨i,h,rfl⟩; omega
    · intro h
      exact ⟨((x-d)/2).toNat,by omega,by omega⟩

theorem whole_count (B : Box) (p r : Int) (d : Nat) :
    c B p r d = insideRuns B.w p d * insideRuns B.h r d := by
  let P := fun s => Touch B p r s ∧ Fits B d s
  have h : Lists P (whole B p r d) := by
    refine ⟨(origins_list B p r).distinct.filter _,?_⟩
    intro s
    simp [whole,P,(origins_list _ _ _).mem]
  have k : Lists P (cross (insideStarts B.w p d) (insideStarts B.h r d)) := by
    refine ⟨cross_distinct (inside_starts _ _ _).distinct (inside_starts _ _ _).distinct,?_⟩
    rintro ⟨x,y⟩
    rw [cross_mem,(inside_starts _ _ _).mem,(inside_starts _ _ _).mem]
    simp only [P,Touch,touches,Fits]
    omega
  rw [c,(h.same k).length_eq,cross_length]
  simp [insideStarts]

def arithmetic (B : Box) (p r : Int) (L : Nat) :=
  let v := fun i : Nat =>
    insideRuns B.w (p+i) (depth L i) * insideRuns B.h (r+i) (depth L i)
  if L = 0 then 0
  else if L = 1 then b B p r - v 0
  else D B p r - (v (middle L) + v (middle L+1) - 1)

theorem arithmetic_eq (B : Box) (p r : Int) (L : Nat) :
    dimension B p r L = arithmetic B p r L := by
  simp [dimension,arithmetic,timeCount,whole_count,depth]

theorem closed_rank (B : Box) (p r : Int) (L : Nat) :
    Has (Reachable B p r L) (2^arithmetic B p r L) := by
  rw [←arithmetic_eq]
  exact finite_rank ..

/-- the penultimate deadline fails for phase zero but already suffices
for phase one. the bound is attained at six and persists afterwards. -/
def specimen : Box := ⟨10,4,8,by decide,by decide,by decide,by decide,by decide⟩

theorem boundary_cases :
    (List.range 8).map (dimension specimen 0 0) = [0,0,12,12,20,20,22,22] ∧
    (List.range 8).map (dimension specimen 1 1) = [0,12,12,20,20,22,22,22] ∧
    D ⟨8,4,4,by decide,by decide,by decide,by decide,by decide⟩ 0 1 = 11 ∧
    D ⟨8,4,4,by decide,by decide,by decide,by decide,by decide⟩ 0 0 = 12 ∧
    dimension ⟨4,1,1,by decide,by decide,by decide,by decide,by decide⟩ 0 1 1 = 1 := by
  decide +kernel

theorem exact_neighbours :
    Has (Reachable specimen 0 0 5) (2^20) ∧
    Has (Reachable specimen 0 0 6) (2^22) ∧
    Has (Reachable specimen 1 1 5) (2^22) := by
  exact ⟨closed_rank specimen 0 0 5,closed_rank specimen 0 0 6,closed_rank specimen 1 1 5⟩

end OneBit.Rank
