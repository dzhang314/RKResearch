module

public import RKCert.ReviewedNative.SDIRK8CentralSecantFoundation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower IntegerPolyRootReplay IntegerPolyRootReplay.Packing LostHead
variable {K : Type*} [Field K]

def dropForm (h a b : K) (f : ℕ→K) := (((((((((((f 0)*(b*(b*b)))+(((f 1)*h)*(b*b)))+(((f 2)*(h*h))*b))+((f 3)*(h*(h*h))))+(((f 4)*(0-a))*(b*b)))+((((f 5)*(0-a))*h)*b))+(((f 6)*(0-a))*(h*h)))+(((f 7)*((0-a)*(0-a)))*b))+(((f 8)*((0-a)*(0-a)))*h))+((f 9)*((0-a)*((0-a)*(0-a)))))

theorem drop_secant {h a b s p : K} (e : Secant h a b 0 s p) :
    b*s= -a ∧ b*p=h := by
  constructor
  · linear_combination e.ss
  · linear_combination e.sp

theorem drop_reduction (h a b s p : K) (f : ℕ→K) (bs : b*s= -a) (bp : b*p=h) :
    dropForm h a b f=b^3*cubicForm f s p := by
  have e : b^3*cubicForm f s p=(f 0)*(b*s)^0*(b*p)^0*b^3+(f 1)*(b*s)^0*(b*p)^1*b^2+(f 2)*(b*s)^0*(b*p)^2*b^1+(f 3)*(b*s)^0*(b*p)^3*b^0+(f 4)*(b*s)^1*(b*p)^0*b^2+(f 5)*(b*s)^1*(b*p)^1*b^1+(f 6)*(b*s)^1*(b*p)^2*b^0+(f 7)*(b*s)^2*(b*p)^0*b^1+(f 8)*(b*s)^2*(b*p)^1*b^0+(f 9)*(b*s)^3*(b*p)^0*b^0 := by unfold cubicForm;ring
  rw [e,bs,bp]
  unfold dropForm
  ring

theorem quadratic_minor {h a b x z t : K} (hz : h+a*x+b*x^2=0) (hr : z+t*x=0) :
    z*(b*z-a*t)-t*(0-h*t)=0 := by
  have e : (0-h*t)+(b*z-a*t)*x=0 := by
    linear_combination b*x*hr-t*hz
  linear_combination (b*z-a*t)*hr-t*e

end RKResearch.Certified.Graded.DepthEight.CentralSecant
