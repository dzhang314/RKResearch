module

public import RKCert.ReviewedNative.SDIRK8OneEndedLossConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

def W1 (g x : K) : K := (-6720+g*(26880))+x*((16800+g*(-94080+g*(80640)))+x*((-13440+g*(120960+g*(-241920+g*(80640))))+x*((3360+g*(-40320+g*(120960+g*(-80640)))))))

set_option maxHeartbeats 2400000 in
theorem tall1 (g x : K) :
    80640*(origins g (seed g (g*x) [])).a=g^3*W1 g x := by
  change 80640*scan [.hop g] (seed g (g*x) []) 0=_
  rw [←read_scan]
  norm_num [oneRead,frontMark,twiceHop,model,slope,feedCoefficient,W1]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
