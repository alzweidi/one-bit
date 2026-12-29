import OneBit.GeneralScale
import OneBit.GeneralAge
import OneBit.Near

/-! a uniform finite catalogue for the two source regions. -/
namespace OneBit.General
open Geometry Wave

theorem exterior_iff (k n : Nat) (w h : Int) (u : Grid)
    (ws : w ≤ 2*2^(n+1)) (hs : h ≤ 2*2^(n+1)) (m : Mask w h) :
    attained (quarter k (n+1)) w h (exterior w h) u m ↔
    attained (quarter k (n+1)) w h (outside (quarter k (n+1))) u m := by
  constructor
  · rintro ⟨p,v,e,rfl⟩
    by_cases far : outside (2^(n+1)) p
    · exact replace k n w h p u ws hs v far
    · exact Near.replace k n w h p u ws hs v far e
  · rintro ⟨p,v,e,rfl⟩
    have := quarter_size k (n+1)
    exact ⟨p,v,distant_exterior (by omega) (by omega) e,rfl⟩

theorem finite_ages (w h : Int) :
    let n := least w h
    (masks n w h).Nodup ∧
    (masks n w h).length ≤ 1417 * (radius w h).toNat^3 ∧
    ∀ b : Nat, 128*radius w h ≤ 2^b → ∀ u : Grid, ∀ m : Mask w h,
      (attained ((2:Int)^b/4) w h (outside ((2:Int)^b/4)) u m ↔ m ∈ masks n w h) ∧
      (attained ((2:Int)^b/4) w h (exterior w h) u m ↔ m ∈ masks n w h) := by
  obtain ⟨nd,len,far⟩ := distant w h
  refine ⟨nd,len,?_⟩
  intro b hb u m
  have f := far b hb u m
  refine ⟨f, Iff.trans ?_ f⟩
  obtain ⟨k,_,q⟩ := quarter_for b (least w h) hb
  obtain ⟨_,ws,hs⟩ := radius_fits w h
  rw [q]
  exact exterior_iff k (least w h) w h u ws hs m

/-- one list for every dyadic side meeting the threshold, both source regions,
    every background and the full set of positive ages. the size bound counts
    distinct masks. the radius is characterised by radius_fits and radius_least. -/
theorem all_rectangles (w h : Int) :
    let n := least w h
    (masks n w h).Nodup ∧
    (masks n w h).length ≤ 1417 * (radius w h).toNat^3 ∧
    ∀ b : Nat, 128*radius w h ≤ 2^b → ∀ u : Grid, ∀ m : Mask w h,
      (positive ((2:Int)^b/4) w h (outside ((2:Int)^b/4)) u m ↔ m ∈ masks n w h) ∧
      (positive ((2:Int)^b/4) w h (exterior w h) u m ↔ m ∈ masks n w h) := by
  obtain ⟨nd,len,finite⟩ := finite_ages w h
  refine ⟨nd,len,?_⟩
  intro b hb u m
  cases b with
  | zero =>
    have := (radius_fits w h).1
    rw [Int.pow_zero] at hb
    omega
  | succ b =>
    obtain ⟨far,ext⟩ := finite (b+1) hb u m
    obtain ⟨k,side,quarterEq⟩ := quarter_for (b+1) (least w h) hb
    have e : 4*((2:Int)^(b+1)/4) = 2^(b+1) := by omega
    exact ⟨(positive_iff b _ w h (outside _) (fun _ _ => Iff.rfl) u m e).trans far,
      (positive_iff b _ w h (exterior w h) (fun _ _ => Iff.rfl) u m e).trans ext⟩

end OneBit.General
