module

public import RKCert.ReviewedNative.SDIRK8SignedSevenCofactors2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem bez_rows2 (i : Fin 12) :
    equalCheck 421249166674228746791672110734681729275580381602196445017243910144 (mixedExpr m2 mult2 constraint2 lift2 zeroSeq zeroSeq i)
      (.atom (rowTarget target2 i))=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.SignedNodal
