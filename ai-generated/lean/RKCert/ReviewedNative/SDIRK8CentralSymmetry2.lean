module

public import RKCert.ReviewedNative.SDIRK8CentralForm2
public import RKCert.ReviewedNative.SDIRK8CentralTwoMatrix
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ThreeCoordinateKernel QuadraticKernel
variable {K : Type*} [Field K]

set_option maxHeartbeats 1500000 in
theorem symmetric2 (g x y : K) : gramTwo g x y=phi2 g (x+y) (x*y) := by
  dsimp only [gramTwo,mrow0,mrow1,mrow2,profile,dot,phi2]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
