module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ShiftedWords
variable {K : Type*} [Field K]

def readHH (g : K) : K := -40320*g^7+141120*g^6-141120*g^5+58800*g^4-11760*g^3+1176*g^2-56*g+1

set_option maxHeartbeats 2000000 in
theorem valueHH [CharZero K] (g : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.hop g,.hop g,.hop g] 1=readHH g := by
  norm_num [model,readHH]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
