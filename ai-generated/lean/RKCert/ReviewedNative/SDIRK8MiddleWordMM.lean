module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ShiftedWords
variable {K : Type*} [Field K]

def readMM (g x y : K) : K := -40320*g^5*x*y+20160*g^5*x+20160*g^5*y-13440*g^5+100800*g^4*x*y-60480*g^4*x-40320*g^4*y+28560*g^4-67200*g^3*x*y+43680*g^3*x+23520*g^3*y-17136*g^3+16800*g^2*x*y-11424*g^2*x-5376*g^2*y+3976*g^2-1680*g*x*y+1176*g*x+504*g*y-376*g+56*x*y-40*x-16*y+12

set_option maxHeartbeats 2000000 in
theorem valueMM [CharZero K] (g x y : K) : 40320*model [.hop g,.mark x,.hop g,.hop g,.hop g,.mark y,.hop g] 1=readMM g x y := by
  norm_num [model,readMM]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
