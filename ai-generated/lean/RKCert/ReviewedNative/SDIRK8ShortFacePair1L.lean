module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem pair1L_0 (g v : K) : 161280*rawD g (g*v) (g*1)=g^6*input p1L g v 0 := by
  change 161280*trace g (g*v) (g*1) [.hop g,.hop g]=_
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cellNN]
  simp only [value,panel,dataNN,input,hor4,values,p1L,IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem pair1L_1 (g v : K) : 161280*rawA true g (g*v) (g*1)=g^6*input p1L g v 1 := by
  change 161280*trace g (g*v) (g*1) [.mark 0,.hop g,.hop g]=_
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cellCNN]
  simp only [value,panel,dataCNN,input,hor4,values,p1L,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.ShortFace
