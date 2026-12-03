module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ShiftedWords
variable {K : Type*} [Field K]

def readMH (g x : K) : K := -40320*g^6*x+20160*g^6+120960*g^5*x-47040*g^5-100800*g^4*x+33600*g^4+33600*g^3*x-10080*g^3-5040*g^2*x+1400*g^2+336*g*x-88*g-8*x+2

set_option maxHeartbeats 2000000 in
theorem valueMH [CharZero K] (g x : K) : 40320*model [.hop g,.mark x,.hop g,.hop g,.hop g,.hop g,.hop g] 1=readMH g x := by
  norm_num [model,readMH]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
