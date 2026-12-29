import OneBit.AsymptoticXor
import OneBit.General

/-! pointwise addition of rectangular masks. -/
namespace OneBit.Asymptotic
open General

def blank {w h : Int} : Mask w h := fun _ _ => false
def combine {w h : Int} (x y : Mask w h) : Mask w h :=
  fun a b => x a b ^^ y a b

theorem cancel_choice {w h : Int} (x y : Mask w h) : combine x (combine x y) = y := by
  funext a b
  simp [combine]

theorem commute {w h : Int} (x y z : Mask w h) :
    combine x (combine y z) = combine y (combine x z) := by
  funext a b
  exact Bool.xor_left_comm _ _ _

theorem neutral {w h : Int} (x : Mask w h) : combine blank x = x := by
  funext a b
  exact Bool.false_xor _

end OneBit.Asymptotic
