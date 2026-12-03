module

public import RKCert.ReviewedNative.SDIRK8ShortFacePair1S
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord1S0
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord1S1
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord1S2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem fit1S (g v : K) : Fits false g (g*1) (g*v) v p1S := by
  refine ⟨pair1S_0 g v,pair1S_1 g v,?_⟩
  intro i
  fin_cases i
  · exact word1S_0 g v
  · exact word1S_1 g v
  · exact word1S_2 g v
  · exact word1S_3 g v
  · exact word1S_4 g v
  · exact word1S_5 g v

end RKResearch.Certified.Graded.DepthEight.ShortFace
