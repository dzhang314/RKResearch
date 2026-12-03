module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ShiftedWords
variable {K : Type*} [Field K]
def twoReadHM (g y : K) : K := 40320*g^5*y-20160*g^5-100800*g^4*y+60480*g^4+67200*g^3*y-43680*g^3-16800*g^2*y+11424*g^2+1680*g*y-1176*g-56*y+40

set_option maxHeartbeats 1400000 in
theorem twoWordHM [CharZero K] (g y : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.mark y,.hop g] 1=twoReadHM g y := by
  norm_num [model,twoReadHM]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
