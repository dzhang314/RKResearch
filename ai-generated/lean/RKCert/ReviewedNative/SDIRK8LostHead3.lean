module

public import RKCert.ReviewedNative.SDIRK8OneEndedLossConditions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

def W3 (g x : K) : K := (-224+g*(4032+g*(-20160+g*(26880))))+x*((560+g*(-11424+g*(70560+g*(-147840+g*(80640)))))+x*((-448+g*(11424+g*(-94080+g*(295680+g*(-322560+g*(80640))))))+x*((112+g*(-3360+g*(33600+g*(-134400+g*(201600+g*(-80640)))))))))

set_option maxHeartbeats 2400000 in
theorem tall3 (g x : K) :
    80640*(origins g (seed g (g*x) [])).c=g^3*W3 g x := by
  change 80640*scan [.hop g,.hop g,.hop g] (seed g (g*x) []) 0=_
  rw [←read_scan]
  norm_num [oneRead,frontMark,twiceHop,model,slope,feedCoefficient,W3]
  ring

end RKResearch.Certified.Graded.DepthEight.LostHead
