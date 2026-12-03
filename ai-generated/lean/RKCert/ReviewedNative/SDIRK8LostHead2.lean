module

public import RKCert.ReviewedNative.SDIRK8OneEndedLossConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

def W2 (g x : K) : K := (-1344+g*(13440+g*(-26880)))+x*((3360+g*(-40320+g*(120960+g*(-80640))))+x*((-2688+g*(43680+g*(-201600+g*(282240+g*(-80640)))))+x*((672+g*(-13440+g*(80640+g*(-161280+g*(80640))))))))

set_option maxHeartbeats 2400000 in
theorem tall2 (g x : K) :
    80640*(origins g (seed g (g*x) [])).b=g^3*W2 g x := by
  change 80640*scan [.hop g,.hop g] (seed g (g*x) []) 0=_
  rw [←read_scan]
  norm_num [oneRead,frontMark,twiceHop,model,slope,feedCoefficient,W2]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
