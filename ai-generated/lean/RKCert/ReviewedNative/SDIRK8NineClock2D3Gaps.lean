module

public import RKCert.ReviewedNative.SDIRK8NineClock2D3Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D3
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

set_option exponentiation.threshold 256 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gap_rows (i : Fin 9) : check pencilThree2 159 20 (prod law (prefixInv i) (gaps law sites i)) (castP [1])=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D3
