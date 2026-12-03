module

public import RKCert.ReviewedNative.SDIRK8ShortFacePair2S
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord2S0
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord2S1
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord2S2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem fit2S (g v : K) : Fits false g (g*2) (g*v) v p2S := by
  refine ⟨pair2S_0 g v,pair2S_1 g v,?_⟩
  intro i
  fin_cases i
  · exact word2S_0 g v
  · exact word2S_1 g v
  · exact word2S_2 g v
  · exact word2S_3 g v
  · exact word2S_4 g v
  · exact word2S_5 g v

end RKResearch.Certified.Graded.DepthEight.ShortFace
