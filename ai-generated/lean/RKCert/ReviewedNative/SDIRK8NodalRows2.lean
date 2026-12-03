module

public import RKCert.ReviewedNative.SDIRK8NodalCofactors2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
open ThreeClocks OrientedPencil DepthEight.LostHead DepthEight.ShortFace IntegerPolyRootReplay IntegerPolyRootReplay.Packing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem original_rows2 (i : Fin 12) :
    equalCheck 220855883097298041197912187592864814478435487109452369765200775161577472 (mixedExpr m2 shiftU2 critical2 shiftV2 zeroSeq zeroSeq i)
      (.atom (rowTarget nodalTarget2 i))=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.OrdinaryNodal
