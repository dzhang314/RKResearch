module

public import RKCert.ReviewedNative.SDIRK8CentralSecantFoundation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

def quadRow (h a b : K) (f : ℕ→K) : Triple K :=
  ⟨((((((((((f 0)*(b*(b*(b*(b*b)))))+(((f 1)*(b*(b*(b*b))))*(0-h)))+(((f 2)*(b*b))*(0-(h*((b*(0-h))-(a*(0-a)))))))+((f 3)*(0-(h*((b*(0-(h*((b*(0-h))-(a*(0-a))))))-(a*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a)))))))))))+(((f 5)*(((2:ℤ):K)*(b*(b*b))))*(0-(h*(0-a)))))+(((f 6)*(((2:ℤ):K)*b))*(0-(h*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a)))))))))+(((f 7)*(((4:ℤ):K)*(b*(b*(b*b)))))*(0-h)))+(((f 8)*(((4:ℤ):K)*(b*b)))*(0-(h*((b*(0-h))-(a*(0-a)))))))+(((f 9)*(((8:ℤ):K)*(b*(b*b))))*(0-(h*(0-a))))),(((((((((((f 1)*(b*(b*(b*b))))*(0-a))+(((f 2)*(b*b))*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a)))))))+((f 3)*((b*(0-(h*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a))))))))-(a*((b*(0-(h*((b*(0-h))-(a*(0-a))))))-(a*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a)))))))))))+((f 4)*(((2:ℤ):K)*(b*(b*(b*(b*b)))))))+(((f 5)*(((2:ℤ):K)*(b*(b*b))))*((b*(0-h))-(a*(0-a)))))+(((f 6)*(((2:ℤ):K)*b))*((b*(0-(h*((b*(0-h))-(a*(0-a))))))-(a*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a)))))))))+(((f 7)*(((4:ℤ):K)*(b*(b*(b*b)))))*(0-a)))+(((f 8)*(((4:ℤ):K)*(b*b)))*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a)))))))+(((f 9)*(((8:ℤ):K)*(b*(b*b))))*((b*(0-h))-(a*(0-a))))),0⟩

set_option maxHeartbeats 2600000 in
theorem quad_reduction (h a b x : K) (f : ℕ→K) (hz : h+a*x+b*x^2=0) :
    aff (quadRow h a b f) x 0=b^5*cubicForm f (2*x) (x*x) := by
  dsimp only [aff,quadRow,cubicForm]
  linear_combination (((((((((((-1:ℤ):K)*((f 1)*(b*(b*(b*b)))))+(((f 2)*(b*b))*((0-((b*(0-h))-(a*(0-a))))+((b*x)*((0-(0-a))+(((-1:ℤ):K)*(b*x)))))))+((f 3)*((0-((b*(0-(h*((b*(0-h))-(a*(0-a))))))-(a*((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a))))))))+((b*x)*((0-((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a))))))+((b*x)*((0-((b*(0-h))-(a*(0-a))))+((b*x)*((0-(0-a))+(((-1:ℤ):K)*(b*x)))))))))))+(((f 5)*(((2:ℤ):K)*(b*(b*b))))*((0-(0-a))+(((-1:ℤ):K)*(b*x)))))+(((f 6)*(((2:ℤ):K)*b))*((0-((b*(0-(h*(0-a))))-(a*((b*(0-h))-(a*(0-a))))))+((b*x)*((0-((b*(0-h))-(a*(0-a))))+((b*x)*((0-(0-a))+(((-1:ℤ):K)*(b*x)))))))))+(((-1:ℤ):K)*((f 7)*(((4:ℤ):K)*(b*(b*(b*b)))))))+(((f 8)*(((4:ℤ):K)*(b*b)))*((0-((b*(0-h))-(a*(0-a))))+((b*x)*((0-(0-a))+(((-1:ℤ):K)*(b*x)))))))+(((f 9)*(((8:ℤ):K)*(b*(b*b))))*((0-(0-a))+(((-1:ℤ):K)*(b*x))))))*hz

end RKResearch.Certified.Graded.DepthEight.CentralSecant
