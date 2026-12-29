import OneBit.Frontiers
import OneBit.Checked

/-! a second calculation compares centres with horizontal shifts whose
    leading three digits are 011 or 100. all vertical and time digits are free. -/
namespace OneBit.Table
open Closure

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows := decode size value
def branches (ds : List Nat) (i : Nat) :=
  ds.foldr (fun d acc => bit (edge i d) ||| acc) 0
def fan (ds : List Nat) (s : Nat) := filterMap size s (branches ds)
def grow (ds : List Nat) (l : List Nat) :=
  unique (l.flatMap fun w => ds.map (fun d => expand w d 2))

theorem branch_hit (ds : List Nat) (i j : Nat) :
    (branches ds i).testBit j = true ↔ ∃ d ∈ ds, j = edge i d := by
  induction ds with
  | nil => simp [branches]
  | cons d ds ih =>
    change (bit (edge i d) ||| branches ds i).testBit j = true ↔ _
    simp [ih]

theorem fan_eq {ds : List Nat} (h : ∀ d ∈ ds, d < 8) (s : Nat) :
    grow ds (rows s) = rows (fan ds s) := by
  apply same (sorted _) (order_val checked _)
  intro z
  simp only [unique,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
    List.contains_iff_mem,List.mem_flatMap,List.mem_map,rows,mem_decode,fan,hitFilter,branch_hit]
  constructor
  · rintro ⟨_,⟨i,hi,g,rfl⟩,d,hd,rfl⟩
    have f := entry checked hi (h d hd)
    exact ⟨_,f.1,⟨i,hi,g,d,hd,rfl⟩,f.2.1⟩
  · rintro ⟨_,_,⟨i,hi,g,d,hd,rfl⟩,rfl⟩
    exact ⟨_,⟨i,hi,g,rfl⟩,d,hd,(entry checked hi (h d hd)).2.1.symm⟩

theorem rows_union (s t : Nat) : unique (rows s ++ rows t) = rows (s ||| t) := by
  apply same (sorted _) (order_val checked _)
  intro z
  simp only [unique,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
    List.contains_iff_mem,List.mem_append,rows,mem_decode,Nat.testBit_or,Bool.or_eq_true]
  grind

theorem start_rows : [start] = rows centre0 := by decide +kernel

theorem centre_step {n a b : Nat} (h : origin n = rows a) (e : fan [0,4] a = b) :
    origin (n+1) = rows b := by
  change grow [0,4] (origin n) = rows b
  rw [h,fan_eq (ds:=[0,4]) (by simp),e]

theorem oc0 : origin 0 = rows centre0 := start_rows
theorem oc1 : origin 1 = rows centre1 := centre_step oc0 (by decide +kernel)
theorem oc2 : origin 2 = rows centre2 := centre_step oc1 (by decide +kernel)
theorem oc3 : origin 3 = rows centre3 := centre_step oc2 (by decide +kernel)
theorem oc4 : origin 4 = rows centre4 := centre_step oc3 (by decide +kernel)
theorem oc5 : origin 5 = rows centre5 := centre_step oc4 (by decide +kernel)
theorem oc6 : origin 6 = rows centre6 := centre_step oc5 (by decide +kernel)
theorem oc7 : origin 7 = rows centre7 := centre_step oc6 (by decide +kernel)
theorem oc8 : origin 8 = rows centre8 := centre_step oc7 (by decide +kernel)
theorem oc9 : origin 9 = rows centre8 := centre_step oc8 (by decide +kernel)

def axis (a : Nat) := digits.filter (fun d => d%2 == a)
theorem axis_eq (a s : Nat) : grow (axis a) (rows s) = rows (fan (axis a) s) :=
  fan_eq (by intro d h; exact List.mem_range.mp (List.mem_filter.mp h).1) _

theorem aux_eq (a b c : Nat) :
    auxiliary [a,b,c] = rows (fan (axis c) (fan (axis b) (fan (axis a) centre0))) := by
  change grow (axis c) (grow (axis b) (grow (axis a) [start])) = _
  rw [start_rows,axis_eq,axis_eq,axis_eq]

theorem flank_step {n a b : Nat} (h : shifted n = rows a) (e : fan digits a = b) :
    shifted (n+1) = rows b := by
  change grow digits (shifted n) = _
  rw [h,fan_eq (ds:=digits) (by simp [digits]),e]

theorem fs0 : shifted 0 = rows flank0 := by
  rw [shifted,aux_eq,aux_eq,rows_union]
  exact congrArg rows (by decide +kernel)
theorem fs1 : shifted 1 = rows flank1 := flank_step fs0 (by decide +kernel)
theorem fs2 : shifted 2 = rows flank2 := flank_step fs1 (by decide +kernel)
theorem fs3 : shifted 3 = rows flank3 := flank_step fs2 (by decide +kernel)
theorem fs4 : shifted 4 = rows flank4 := flank_step fs3 (by decide +kernel)
theorem fs5 : shifted 5 = rows flank5 := flank_step fs4 (by decide +kernel)
theorem fs6 : shifted 6 = rows flank5 := flank_step fs5 (by decide +kernel)

def six : List Nat := [131072,16842753,33685506,50495491,67207172,83951621]
def containsAll (a b : List Nat) := a.all b.contains

theorem exact_six {l : List Nat} (h : containsAll l six) (g : containsAll six l) :
    unique l = six := by
  apply same (sorted _) (by unfold ordered six; decide)
  simp only [containsAll,List.all_eq_true,List.contains_iff_mem] at h g
  intro z
  simp only [unique,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
    List.contains_iff_mem]
  exact ⟨h z,g z⟩

theorem holes {n a b : Nat} (e : origin (n+3) = rows a) (t : shifted n = rows b)
    (h : containsAll ((rows a).map restrictSix) six)
    (g : containsAll six ((rows a).map restrictSix)) :
    missing n = six.filter (fun w => !(((rows b).map restrictSix).contains w)) := by
  unfold missing
  rw [e,t,exact_six h g]

theorem restriction :
    origin 9 = origin 8 ∧ shifted 6 = shifted 5 ∧
    (missing 2).length = 2 ∧ missing 3 = [] ∧ missing 4 = [] ∧ missing 5 = [] := by
  refine ⟨oc9.trans oc8.symm,fs6.trans fs5.symm,?_,?_,?_,?_⟩
  · rw [holes oc5 fs2 (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [holes oc6 fs3 (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [holes oc7 fs4 (by decide +kernel) (by decide +kernel)]; decide +kernel
  · rw [holes oc8 fs5 (by decide +kernel) (by decide +kernel)]; decide +kernel

end OneBit.Table
