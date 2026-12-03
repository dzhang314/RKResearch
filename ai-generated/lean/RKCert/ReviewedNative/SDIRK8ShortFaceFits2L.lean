module

public import RKCert.ReviewedNative.SDIRK8ShortFacePair2L
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord2L0
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord2L1
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord2L2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem fit2L (g v : K) : Fits true g (g*v) (g*2) v p2L := by
  refine ⟨pair2L_0 g v,pair2L_1 g v,?_⟩
  intro i
  fin_cases i
  · exact word2L_0 g v
  · exact word2L_1 g v
  · exact word2L_2 g v
  · exact word2L_3 g v
  · exact word2L_4 g v
  · exact word2L_5 g v

end RKResearch.Certified.Graded.DepthEight.ShortFace
