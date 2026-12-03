module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ShiftedWords
variable {K : Type*} [Field K]
def twoReadMM (g x y : K) : K := 40320*g^4*x*y-20160*g^4*x-20160*g^4*y+13440*g^4-80640*g^3*x*y+47040*g^3*x+33600*g^3*y-23520*g^3+40320*g^2*x*y-25200*g^2*x-15120*g^2*y+10752*g^2-6720*g*x*y+4368*g*x+2352*g*y-1680*g+336*x*y-224*x-112*y+80

set_option maxHeartbeats 1400000 in
theorem twoWordMM [CharZero K] (g x y : K) : 40320*model [.hop g,.mark x,.hop g,.hop g,.mark y,.hop g] 1=twoReadMM g x y := by
  norm_num [model,twoReadMM]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
