module

public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
public import RKCert.ReviewedNative.SDIRK8MiddleMomentMatrix
public import RKCert.ReviewedNative.SDIRK8MiddleWordMM
public import RKCert.ReviewedNative.SDIRK8MiddleWordMH
public import RKCert.ReviewedNative.SDIRK8MiddleWordHM
public import RKCert.ReviewedNative.SDIRK8MiddleWordHH
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ThreeCoordinateKernel ShiftedWords Accelerated CubicReads
variable {K : Type*} [Field K] [CharZero K]

def strictThree (g : K) : List (Letter K) := [.hop g,.hop g,.hop g]

private def form (a e b f i j k l : K) := (-b)*(a*i-e*j)-f*(a*k-e*l)

omit [CharZero K] in
private theorem scaled (d g t u : K) (w : List (Letter K)) : d*trace g t u w=
    form (slope g t) (feedCoefficient g t) (slope g u) (feedCoefficient g u)
    (d*model (frontMark g t++(w++dualMark g u)) 1) (d*model (twiceHop g++(w++dualMark g u)) 1)
    (d*model (frontMark g t++(w++twiceHop g)) 1) (d*model (twiceHop g++(w++twiceHop g)) 1) := by
  unfold trace form
  ring

set_option maxHeartbeats 2000000 in
theorem scalar_model (g x y : K) :
    40320*trace g (g*x) (g*y) (strictThree g)=g^6*rawCubic g x y := by
  rw [scaled]
  simp only [frontMark,dualMark,twiceHop,strictThree,List.cons_append,List.nil_append,
    valueMM,valueHM,valueMH,valueHH]
  dsimp only [form,slope,feedCoefficient,readMM,readHM,readMH,readHH,
    rawCubic,signal,profile,row0,row1,row2,dot]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
