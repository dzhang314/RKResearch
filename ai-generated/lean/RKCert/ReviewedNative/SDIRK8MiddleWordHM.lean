module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ShiftedWords
variable {K : Type*} [Field K]

def readHM (g y : K) : K := -40320*g^6*y+20160*g^6+120960*g^5*y-73920*g^5-100800*g^4*y+67200*g^4+33600*g^3*y-23520*g^3-5040*g^2*y+3640*g^2+336*g*y-248*g-8*y+6

set_option maxHeartbeats 2000000 in
theorem valueHM [CharZero K] (g y : K) : 40320*model [.hop g,.hop g,.hop g,.hop g,.hop g,.mark y,.hop g] 1=readHM g y := by
  norm_num [model,readHM]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
