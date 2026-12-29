import OneBit.GeneralAll
import OneBit.RankParity

/-! small, non-dyadic and misaligned examples guard the conventions in the paper. -/
namespace OneBit.Boundaries
open General Rank

theorem scales :
    radius 1 1 = 2 ∧ radius 4 4 = 2 ∧ radius 5 4 = 4 ∧
    radius 4 5 = 4 ∧ radius 8 1 = 4 ∧ radius 1 9 = 8 ∧
    radius 32 32 = 16 := by decide +kernel

theorem odd_edges :
    General.inside 5 (-2) ∧ General.inside 5 2 ∧ ¬General.inside 5 (-3) ∧ ¬General.inside 5 3 ∧
    General.inside 4 (-2) ∧ ¬General.inside 4 2 := by
  unfold General.inside
  decide +kernel

def testBox : Box := ⟨10,4,8,by decide,by decide,by decide,by decide,by decide⟩
def square : Box := ⟨10,4,4,by decide,by decide,by decide,by decide,by decide⟩

theorem sharp :
    (List.range 8).map (dimension testBox 0 0) = [0,0,12,12,20,20,22,22] := by
  decide +kernel

theorem offsets :
    D square 0 0 = 12 ∧ D square 1 0 = 11 ∧ D square 0 1 = 11 ∧ D square 1 1 = 12 := by
  decide +kernel

end OneBit.Boundaries
