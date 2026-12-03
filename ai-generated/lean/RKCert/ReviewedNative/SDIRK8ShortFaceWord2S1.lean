module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
theorem word2S_2 (g v : K) :
    80640*front g (g*2) (readWord false g (g*v) 2)=g^3*input p2S g v 4 := by
  rw [three_reads]
  apply congrArg (fun z:K=>g^3*z)
  norm_num [readWord,flagWord,shorter,markCode,model,profile,input,p2S,hor4,values,IntegerPolyRootReplay.eval]
  ring

set_option maxHeartbeats 1800000 in
theorem word2S_3 (g v : K) :
    80640*front g (g*2) (readWord false g (g*v) 3)=g^3*input p2S g v 5 := by
  rw [three_reads]
  apply congrArg (fun z:K=>g^3*z)
  norm_num [readWord,flagWord,shorter,markCode,model,profile,input,p2S,hor4,values,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthEight.ShortFace
