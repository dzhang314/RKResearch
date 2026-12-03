module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem mass2 (g v : K) : 161280*rawM g (g*2) (g*v)=g^6*hor4 v (values g m2) := by
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,rawM,cellNNN]
  simp only [value,panel,dataNNN,hor4,values,m2,IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem pair2S_0 (g v : K) : 161280*rawD g (g*2) (g*v)=g^6*input p2S g v 0 := by
  change 161280*trace g (g*2) (g*v) [.hop g,.hop g]=_
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cellNN]
  simp only [value,panel,dataNN,input,hor4,values,p2S,IntegerPolyRootReplay.eval]
  push_cast
  ring

theorem pair2S_1 (g v : K) : 161280*rawA false g (g*2) (g*v)=g^6*input p2S g v 1 := by
  change 161280*trace g (g*2) (g*v) [.hop g,.mark 0,.hop g]=_
  rw [show (161280:K)=4*40320 by norm_num,mul_assoc,cellNCN]
  simp only [value,panel,dataNCN,input,hor4,values,p2S,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.ShortFace
