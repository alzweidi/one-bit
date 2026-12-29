import OneBit.OddRead
import OneBit.Sets
import OneBit.Checked

/-! the first four rows determine the fifth for the prefix b5a5.
    first check which terminal transitions can give this prefix, then
    inspect the two-step readout for every incoming edge to those rows. -/
namespace OneBit.Odd
open Geometry General Wave Closure Table

private def candidates : Nat :=
  bit 551 ||| bit 553 ||| bit 557 ||| bit 559 ||| bit 608 ||| bit 1122 ||| bit 1359 ||| bit 1429

private def screen (j e : Nat) : Bool :=
  (Table.pixel j e == 0xb5a5) == (e == 1 && candidates.testBit j)

private def finish (i d : Nat) : Bool :=
  !(candidates.testBit (edge i d)) || raster (value i) d 1 == 0xb5a5a

section
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem screened : every 0 (fun j => every 0 (screen j) 8) size = true := by
  decide +kernel

private theorem finished : every 0 (fun i => every 0 (finish i) 8) size = true := by
  decide +kernel

end

private theorem terminal {i d e : Nat} (hi : i < size) (hd : d < 8) (he : e < 8)
    (hpre : readFour (expand (value i) d 2) e = 0xb5a5) :
    raster (value i) d e = 0xb5a5a := by
  obtain ⟨hj, hv, _⟩ := entry checked hi hd
  have px : Table.pixel (edge i d) e = 0xb5a5 := by
    rw [(entry checked hj he).2.2.1, hv, hpre]
  have s := holds (holds screened (edge i d) (by omega) (by omega)) e (by omega) (by omega)
  rw [screen, beq_iff_eq, px, beq_self_eq_true] at s
  have r := s.symm
  rw [Bool.and_eq_true, beq_iff_eq] at r
  obtain ⟨rfl, hit⟩ := r
  have f := holds (holds finished i (by omega) (by omega)) d (by omega) (by omega)
  simpa [finish, hit] using f

theorem forced_row {q : Int} {p : Point} {i d e : Nat} (hi : i < Table.size)
    (h : Refine.Window (Table.value i) (4*q) p.x p.y p.t)
    (hd : d < 8) (he : e < 8) (hq : 3 ≤ q)
    (validxy : Spatial (4*q) (child (child p d) e))
    (ext : exterior 4 5 (child (child p d) e)) (u : Grid)
    (hpre : encode (read (4*q) 4 5 (child (child p d) e) u) / 16 = 0xb5a5) :
    encode (read (4*q) 4 5 (child (child p d) e) u) = 0xb5a5a := by
  rw [prefix_eq h hd he hq validxy ext u] at hpre
  rw [← raster_eq h hd he hq validxy ext u]
  exact terminal hi hd he hpre

theorem avoids {q : Int} {p : Point} {i d e : Nat} (hi : i < Table.size)
    (h : Refine.Window (Table.value i) (4*q) p.x p.y p.t)
    (hd : d < 8) (he : e < 8) (hq : 3 ≤ q)
    (validxy : Spatial (4*q) (child (child p d) e))
    (ext : exterior 4 5 (child (child p d) e)) (u : Grid) :
    encode (read (4*q) 4 5 (child (child p d) e) u) ≠ 0xb5a59 := by
  intro bad
  have forced := forced_row hi h hd he hq validxy ext u (by rw [bad])
  rw [bad] at forced
  contradiction

end OneBit.Odd
