module

public import RKCert.ReviewedNative.SDIRK8NineClock1D12Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

set_option exponentiation.threshold 512 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem middle_row : check pencilTwelve1 271 38 (prod law (sites 4) (fourRead law yr (p1S 0))) (fourRead law yr (p1S 1))=true := by
  decide

set_option exponentiation.threshold 256 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem site_rows (i : Fin 9) : check pencilTwelve1 69 1 (clockForm law 1 yr (sites 4) i) (sites i)=true := by
  fin_cases i <;> decide

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
