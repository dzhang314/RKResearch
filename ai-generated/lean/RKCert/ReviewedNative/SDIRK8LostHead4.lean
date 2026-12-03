module

public import RKCert.ReviewedNative.SDIRK8OneEndedLossConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

def W4 (g x : K) : K := (-32+g*(896+g*(-8064+g*(26880+g*(-26880)))))+x*((80+g*(-2464+g*(25536+g*(-107520+g*(174720+g*(-80640))))))+x*((-64+g*(2352+g*(-30240+g*(168000+g*(-403200+g*(362880+g*(-80640)))))))+x*((16+g*(-672+g*(10080+g*(-67200+g*(201600+g*(-241920+g*(80640))))))))))

set_option maxHeartbeats 2400000 in
theorem tall4 (g x : K) :
    80640*(origins g (seed g (g*x) [])).d=g^3*W4 g x := by
  change 80640*scan [.hop g,.hop g,.hop g,.hop g] (seed g (g*x) []) 0=_
  rw [←read_scan]
  norm_num [oneRead,frontMark,twiceHop,model,slope,feedCoefficient,W4]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
