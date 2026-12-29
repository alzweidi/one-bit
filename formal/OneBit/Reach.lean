import OneBit.Geometry
import OneBit.Readout
import OneBit.Physical

/-! the 4×4 theorem in terms of actual impulses and two board evolutions. -/
namespace OneBit.Reach
open Closure Geometry Readout

def region (q : Int) (p : Point) (tag : Nat) : Prop :=
  (tag = 0 ∧ outside q p) ∨ (tag = 1 ∧ outside 2 p)

/-- q is a quarter of the final side. each spatial coordinate p represents
the source -p-1. ages range over one full (possibly non-minimal) period. -/
def attained (q : Int) (tag : Nat) (u : Wave.Grid) (m : Nat) : Prop :=
  ∃ p : Point, valid q p ∧ region q p tag ∧
    raster (difference (4*q) p.x p.y p.t u) = m

theorem small_mod (x n : Int) (a : -n < x) (b : x < n) (h : x % n = 0) :
    x = 0 := by
  by_cases e : x < 0
  · have hx : (x+n) % n = 0 := by simp [h]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hx
    omega
  · rwa [Int.emod_eq_of_lt (by omega) b] at h

theorem clears {q : Int} (hq : 2 ≤ q) {p : Point} (v : valid q p)
    {tag : Nat} (r : region q p tag) : Outside (4*q) p.x p.y := by
  intro a b ha ha' hb hb'
  simp only [Wave.move, Wave.delta, decide_eq_false_iff_not]
  rintro ⟨x,y⟩
  unfold valid at v
  unfold region outside at r
  have hx := small_mod _ _ (by omega) (by omega) x
  have hy := small_mod _ _ (by omega) (by omega) y
  omega

theorem tag_equiv (q : Int) (p : Point) (d tag : Nat) (ht : tag ≤ 1) :
    label q p tag ↔ region (2*q) (child p d) tag := by
  simp only [region,label,outside,child]
  omega

def quarter (n : Nat) : Int := 2 * 2^n

theorem membership (n tag : Nat) (ht : tag ≤ 1) (u : Wave.Grid) (m : Nat) :
    m ∈ effects n tag ↔ attained (quarter n) tag u m := by
  have le : 2 ≤ quarter n := by
    have : (0:Int) < 2^n := Int.pow_pos (by decide)
    unfold quarter
    omega
  have sides : 4 * quarter n = 2 * (4 * (2:Int)^n) := by unfold quarter; omega
  rw [mem_readout]
  constructor
  · rintro ⟨z,hz,rfl,d,hd,rfl⟩
    obtain ⟨p,hp,hl,w⟩ := (good_levels n).1 z hz
    have r := (tag_equiv _ _ d _ ht).mp hl
    have o := clears le (grow hp hd) r
    refine ⟨_,grow hp hd,r,?_⟩
    rw [sides] at o ⊢
    exact (from_window _ _ _ _ _ _ u hd w o).symm
  · rintro ⟨p,hp,r,rfl⟩
    obtain ⟨a,d,ha,hd,rfl⟩ := shrink hp
    obtain ⟨z,hz,zl,w⟩ := (good_levels n).2 a ha tag ((tag_equiv _ _ d _ ht).mpr r)
    have o := clears le (grow ha hd) r
    refine ⟨_,hz,zl,d,hd,?_⟩
    rw [sides] at o ⊢
    exact from_window _ _ _ _ _ _ u hd w o

def catalogue : List Nat := Physical.members (Physical.distant 6)

theorem agree : effects 3 0 = catalogue := Table.direct

theorem exact_set (k tag : Nat) (ht : tag ≤ 1) (u : Wave.Grid) (m : Nat) :
    attained (quarter (3+k)) tag u m ↔ m ∈ catalogue := by
  rw [← membership _ _ ht, ← agree]
  obtain rfl|rfl : tag = 0 ∨ tag = 1 := by omega
  · rw [(stable_four k).1]
  · rw [(stable_four k).2]

theorem exact_count : catalogue.Nodup ∧ catalogue.length = 1147 := by
  constructor
  · exact List.nodup_range.filter _
  · exact Physical.cardinalities.1

theorem two (k tag : Nat) (ht : tag ≤ 1) (u : Wave.Grid) (x : Nat) (hx : x < 65536) :
    Physical.admissible x = true ↔
      ∃ y, attained (quarter (3+k)) tag u y ∧ attained (quarter (3+k)) tag u (x ^^^ y) := by
  simp only [exact_set _ _ ht, catalogue, Physical.members, List.mem_filter,
    List.mem_range, Physical.two_edits x hx]
  constructor
  · rintro ⟨y,hy,ha,hb⟩
    exact ⟨y,⟨hy,ha⟩,Nat.xor_lt_two_pow (n:=16) hx hy,hb⟩
  · rintro ⟨y,⟨hy,ha⟩,_,hb⟩
    exact ⟨y,hy,ha,hb⟩

end OneBit.Reach

namespace OneBit.Reach

/-- both permitted source sets on side 64 * 2^k give the same list
of 1,147 masks, on every input grid. the list has no duplicates. -/
theorem main (k : Nat) (u : Wave.Grid) :
    catalogue.Nodup ∧ catalogue.length = 1147 ∧
    4 * quarter (3+k) = 64 * (2:Int)^k ∧
    ∀ m, (attained (quarter (3+k)) 0 u m ↔ m ∈ catalogue) ∧
         (attained (quarter (3+k)) 1 u m ↔ m ∈ catalogue) := by
  refine ⟨exact_count.1, exact_count.2, ?_,fun m =>
    ⟨exact_set k 0 (by decide) u m,exact_set k 1 (by decide) u m⟩⟩
  unfold quarter
  rw [Int.pow_add]
  omega

end OneBit.Reach
