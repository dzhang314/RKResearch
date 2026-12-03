module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ShiftedWords
variable {K : Type*} [Field K]
def twoReadMH (g x : K) : K := 40320*g^5*x-20160*g^5-100800*g^4*x+40320*g^4+67200*g^3*x-23520*g^3-16800*g^2*x+5376*g^2+1680*g*x-504*g-56*x+16

set_option maxHeartbeats 1400000 in
theorem twoWordMH [CharZero K] (g x : K) : 40320*model [.hop g,.mark x,.hop g,.hop g,.hop g,.hop g] 1=twoReadMH g x := by
  norm_num [model,twoReadMH]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
