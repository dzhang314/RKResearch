module

public import RKCert.ReviewedNative.GradedStrictPowerWord
public import RKCert.ReviewedNative.SDIRK8CentralTwoMatrix
public import RKCert.ReviewedNative.SDIRK8CentralTwoWordMM
public import RKCert.ReviewedNative.SDIRK8CentralTwoWordHM
public import RKCert.ReviewedNative.SDIRK8CentralTwoWordMH
public import RKCert.ReviewedNative.SDIRK8CentralTwoWordHH
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open ThreeCoordinateKernel QuadraticKernel ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K]

private def form (a e b f i j k l : K) := (-b)*(a*i-e*j)-f*(a*k-e*l)

private theorem scaled (d g t u : K) (w : List (Letter K)) :
    d*trace g t u w=form (slope g t) (feedCoefficient g t) (slope g u) (feedCoefficient g u)
    (d*model (frontMark g t++(w++dualMark g u)) 1) (d*model (twiceHop g++(w++dualMark g u)) 1)
    (d*model (frontMark g t++(w++twiceHop g)) 1) (d*model (twiceHop g++(w++twiceHop g)) 1) := by
  unfold trace form
  ring

set_option maxHeartbeats 1800000 in
theorem two_model [CharZero K] (g x y : K) :
    40320*trace g (g*x) (g*y) (strictN g 2)=g^6*gramTwo g x y := by
  rw [scaled]
  change form _ _ _ _ (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.mark (1-g-g*y),.hop g] 1)
    (40320*model [.hop g,.mark (g+g*x),.hop g,.hop g,.hop g,.hop g] 1)
    (40320*model [.hop g,.hop g,.hop g,.hop g,.hop g,.hop g] 1)=_
  rw [twoWordMM,twoWordHM,twoWordMH,twoWordHH]
  dsimp only [form,slope,feedCoefficient,twoReadMM,twoReadHM,twoReadMH,twoReadHH,gramTwo,mrow0,mrow1,mrow2,profile,dot]
  ring

end RKResearch.Certified.Graded.DepthEight.CentralPower
