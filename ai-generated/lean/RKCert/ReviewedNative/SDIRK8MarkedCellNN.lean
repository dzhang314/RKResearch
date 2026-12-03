module

public import RKCert.ReviewedNative.SDIRK8CentralTwoRealization
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
theorem cellNN (g x y : K) : 40320*trace g (g*x) (g*y) [.hop g,.hop g]=g^6*value dataNN g x y := by
  rw [show [.hop g,.hop g]=(CentralPower.strictN g 2) from rfl,CentralPower.two_model]
  congr 1
  simp only [CentralPower.gramTwo,CentralPower.mrow0,CentralPower.mrow1,CentralPower.mrow2,QuadraticKernel.profile,ThreeCoordinateKernel.dot,value,panel,dataNN,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
