module

public import RKCert.ReviewedNative.SDIRK8NineClock2D12Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

set_option exponentiation.threshold 256 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem middle_row : check pencilTwelve2 204 39 (prod law (sites 4) (fourRead law yr (p2S 0))) (fourRead law yr (p2S 1))=true := by
  decide

set_option exponentiation.threshold 256 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem site_rows (i : Fin 9) : check pencilTwelve2 50 1 (clockForm law 2 yr (sites 4) i) (sites i)=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
