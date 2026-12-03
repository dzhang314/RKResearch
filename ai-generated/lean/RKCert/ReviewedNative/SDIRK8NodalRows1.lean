module

public import RKCert.ReviewedNative.SDIRK8NodalCofactors1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem original_rows1 (i : Fin 12) :
    equalCheck 463168356949264781694283940034751631413079938662562256157830336031652518559744 (mixedExpr m1 shiftU1 critical1 shiftV1 zeroSeq zeroSeq i)
      (.atom (rowTarget nodalTarget1 i))=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
