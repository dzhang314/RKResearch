module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ShiftedWords
variable {K : Type*} [Field K]
def twoReadHH (g : K) : K := 40320*g^6-120960*g^5+100800*g^4-33600*g^3+5040*g^2-336*g+8

set_option maxHeartbeats 1400000 in
theorem twoWordHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.hop g,.hop g] 1=twoReadHH g := by
  norm_num [model,twoReadHH]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
