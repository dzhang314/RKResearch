module

public import RKCert.ReviewedNative.SDIRK8CentralSecantFoundation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

def onRow (h a b c : K) (f : ℕ→K) : Triple K :=
  ⟨((((((((f 0)*(c*(c*(c*c))))+(((f 2)*(c*c))*(0-(h*(0-b)))))+((f 3)*(0-(h*((c*((c*(0-h))-(a*(0-b))))-(b*((c*(0-a))-(b*(0-b)))))))))+(((f 5)*(((2:ℤ):K)*(c*(c*c))))*(0-h)))+(((f 6)*(((2:ℤ):K)*c))*(0-(h*((c*(0-a))-(b*(0-b)))))))+(((f 8)*(((4:ℤ):K)*(c*c)))*(0-(h*(0-b)))))+(((f 9)*(((8:ℤ):K)*(c*(c*c))))*(0-h))),(((((((((f 2)*(c*c))*((c*(0-h))-(a*(0-b))))+((f 3)*((c*(0-(h*((c*(0-a))-(b*(0-b))))))-(a*((c*((c*(0-h))-(a*(0-b))))-(b*((c*(0-a))-(b*(0-b)))))))))+((f 4)*(((2:ℤ):K)*(c*(c*(c*c))))))+(((f 5)*(((2:ℤ):K)*(c*(c*c))))*(0-a)))+(((f 6)*(((2:ℤ):K)*c))*((c*(0-(h*(0-b))))-(a*((c*(0-a))-(b*(0-b)))))))+(((f 8)*(((4:ℤ):K)*(c*c)))*((c*(0-h))-(a*(0-b)))))+(((f 9)*(((8:ℤ):K)*(c*(c*c))))*(0-a))),(((((((((f 1)*(c*(c*(c*c))))+(((f 2)*(c*c))*((c*(0-a))-(b*(0-b)))))+((f 3)*((c*((c*(0-(h*(0-b))))-(a*((c*(0-a))-(b*(0-b))))))-(b*((c*((c*(0-h))-(a*(0-b))))-(b*((c*(0-a))-(b*(0-b)))))))))+(((f 5)*(((2:ℤ):K)*(c*(c*c))))*(0-b)))+(((f 6)*(((2:ℤ):K)*c))*((c*((c*(0-h))-(a*(0-b))))-(b*((c*(0-a))-(b*(0-b)))))))+((f 7)*(((4:ℤ):K)*(c*(c*(c*c))))))+(((f 8)*(((4:ℤ):K)*(c*c)))*((c*(0-a))-(b*(0-b)))))+(((f 9)*(((8:ℤ):K)*(c*(c*c))))*(0-b)))⟩

set_option maxHeartbeats 2600000 in
theorem on_reduction (h a b c x : K) (f : ℕ→K) (hz : value3 h a b c x=0) :
    aff (onRow h a b c f) x (x*x)=c^4*cubicForm f (2*x) (x*x) := by
  dsimp only [aff,onRow,cubicForm]
  unfold value3 at hz
  linear_combination (((((((((f 2)*(c*c))*((0-(0-b))+(((-1:ℤ):K)*(c*x))))+((f 3)*((0-((c*((c*(0-h))-(a*(0-b))))-(b*((c*(0-a))-(b*(0-b))))))+((c*x)*((0-((c*(0-a))-(b*(0-b))))+((c*x)*((0-(0-b))+(((-1:ℤ):K)*(c*x)))))))))+(((-1:ℤ):K)*((f 5)*(((2:ℤ):K)*(c*(c*c))))))+(((f 6)*(((2:ℤ):K)*c))*((0-((c*(0-a))-(b*(0-b))))+((c*x)*((0-(0-b))+(((-1:ℤ):K)*(c*x)))))))+(((f 8)*(((4:ℤ):K)*(c*c)))*((0-(0-b))+(((-1:ℤ):K)*(c*x)))))+(((-1:ℤ):K)*((f 9)*(((8:ℤ):K)*(c*(c*c)))))))*hz

end RKResearch.Certified.Graded.DepthEight.CentralSecant
