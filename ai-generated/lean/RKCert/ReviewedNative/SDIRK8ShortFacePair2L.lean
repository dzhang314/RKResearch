module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem pair2L_0 (g v : K) : 161280*rawD g (g*v) (g*2)=g^6*input p2L g v 0 := by
  change 161280*trace g (g*v) (g*2) [.hop g,.hop g]=_
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cellNN]
  simp only [value,panel,dataNN,input,hor4,values,p2L,IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem pair2L_1 (g v : K) : 161280*rawA true g (g*v) (g*2)=g^6*input p2L g v 1 := by
  change 161280*trace g (g*v) (g*2) [.mark 0,.hop g,.hop g]=_
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cellCNN]
  simp only [value,panel,dataCNN,input,hor4,values,p2L,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.ShortFace
