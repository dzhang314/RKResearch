module

public import RKCert.ReviewedNative.SDIRK8CentralForm3
public import RKCert.ReviewedNative.SDIRK8MiddleCubicRealization
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ThreeCoordinateKernel QuadraticKernel
variable {K : Type*} [Field K]

set_option maxHeartbeats 1500000 in
theorem symmetric3 (g x y : K) : rawCubic g x y=phi3 g (x+y) (x*y) := by
  dsimp only [rawCubic,signal,row0,row1,row2,profile,dot,phi3]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
