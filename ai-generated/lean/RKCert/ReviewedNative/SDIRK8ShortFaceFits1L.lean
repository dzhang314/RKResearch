module

public import RKCert.ReviewedNative.SDIRK8ShortFacePair1L
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord1L0
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord1L1
public import RKCert.ReviewedNative.SDIRK8ShortFaceWord1L2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open FiveFlag ShiftedWords CubicReads Accelerated QuadraticKernel MarkedCell LostHead
variable {K : Type*} [Field K] [CharZero K]

theorem fit1L (g v : K) : Fits true g (g*v) (g*1) v p1L := by
  refine ⟨pair1L_0 g v,pair1L_1 g v,?_⟩
  intro i
  fin_cases i
  · exact word1L_0 g v
  · exact word1L_1 g v
  · exact word1L_2 g v
  · exact word1L_3 g v
  · exact word1L_4 g v
  · exact word1L_5 g v

end RKResearch.Certified.Graded.DepthEight.ShortFace
