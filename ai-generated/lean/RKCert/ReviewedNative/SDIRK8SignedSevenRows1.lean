module

public import RKCert.ReviewedNative.SDIRK8SignedSevenCofactors1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem bez_rows1 (i : Fin 12) :
    equalCheck 53919893334301279589334030174039261347274288845081144962207220498432 (mixedExpr m1 mult1 constraint1 lift1 zeroSeq zeroSeq i)
      (.atom (rowTarget target1 i))=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.SignedNodal
