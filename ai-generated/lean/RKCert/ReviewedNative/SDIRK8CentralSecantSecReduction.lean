module

public import RKCert.ReviewedNative.SDIRK8CentralSecantFoundation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

def secRow (h a b c : K) (f : ℕ→K) : Triple K :=
  ⟨(((((((f 0)*(c*c))+((f 3)*(h*h)))+(((f 5)*c)*h))+(((f 7)*c)*(0-a)))+((f 8)*(h*(0-b))))+((f 9)*((0-(a*(0-b)))+(h*c)))),(((((((((f 2)*c)*h)+((f 3)*(h*a)))+((f 4)*(c*c)))+((f 6)*(h*(0-b))))+(((f 7)*c)*(0-b)))+((f 8)*(h*c)))+((f 9)*((c*(0-a))-(b*(0-b))))),(((((((((f 1)*(c*c))+(((f 2)*c)*a))+((f 3)*((0-(b*h))+(a*a))))+(((f 5)*c)*(0-b)))+((f 6)*((c*h)+(a*(0-b)))))+(((f 7)*c)*c))+((f 8)*(((c*(0-a))-(b*(0-b)))+(a*c))))+((f 9)*((c*(0-b))-(b*c))))⟩

set_option maxHeartbeats 2600000 in
theorem sec_reduction (h a b c s p : K) (f : ℕ→K) (e : Secant h a b c s p) :
    aff (secRow h a b c f) s p=c^2*cubicForm f s p := by
  dsimp only [aff,secRow,cubicForm]
  linear_combination ((((((-1:ℤ):K)*((f 7)*c))+((f 8)*(((-1:ℤ):K)*(c*p))))+((f 9)*((0-(0-b))+(((-1:ℤ):K)*(c*s))))))*e.ss+(((((((f 3)*(0-h))+(((-1:ℤ):K)*((f 5)*c)))+((f 6)*(((-1:ℤ):K)*(c*p))))+((f 8)*(0-(0-b))))+((f 9)*(0-c))))*e.sp+(((((((-1:ℤ):K)*((f 2)*c))+((f 3)*((0-a)+(((-1:ℤ):K)*(c*p)))))+((f 6)*(0-(0-b))))+((f 8)*(0-c))))*e.pp

end RKResearch.Certified.Graded.DepthEight.CentralSecant
