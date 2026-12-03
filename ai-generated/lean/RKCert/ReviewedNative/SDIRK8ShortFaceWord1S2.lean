module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
theorem word1S_4 (g v : K) :
    80640*front g (g*1) (readWord false g (g*v) 4)=g^3*input p1S g v 6 := by
  rw [three_reads]
  apply congrArg (fun z:K=>g^3*z)
  norm_num [readWord,flagWord,shorter,markCode,model,profile,input,p1S,hor4,values,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1800000 in
theorem word1S_5 (g v : K) :
    80640*front g (g*1) (readWord false g (g*v) 5)=g^3*input p1S g v 7 := by
  rw [three_reads]
  apply congrArg (fun z:K=>g^3*z)
  norm_num [readWord,flagWord,shorter,markCode,model,profile,input,p1S,hor4,values,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthEight.ShortFace
