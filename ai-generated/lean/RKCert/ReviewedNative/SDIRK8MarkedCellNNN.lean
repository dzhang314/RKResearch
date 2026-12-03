module

public import RKCert.ReviewedNative.SDIRK8CentralTwoRealization
public import RKCert.ReviewedNative.SDIRK8MiddleCubicRealization
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNNData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
open ShiftedWords Accelerated
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
theorem cellNNN (g x y : K) : 40320*trace g (g*x) (g*y) [.hop g,.hop g,.hop g]=g^6*value dataNNN g x y := by
  rw [show [.hop g,.hop g,.hop g]=QuadraticKernel.strictThree g from rfl,QuadraticKernel.scalar_model]
  congr 1
  simp only [QuadraticKernel.rawCubic,QuadraticKernel.signal,QuadraticKernel.row0,QuadraticKernel.row1,QuadraticKernel.row2,QuadraticKernel.profile,ThreeCoordinateKernel.dot,value,panel,dataNNN,IntegerPolyRootReplay.eval]
  push_cast
  ring

end RKResearch.Certified.Graded.DepthEight.MarkedCell
