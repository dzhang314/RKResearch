module
public import ERK12WeightXCubicScalarData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic


noncomputable section
variable {R : Type*} [CommRing R]

def mC0 (x : R) : R :=
  273 + (-3640)*x + 16380*x^2 + (-32760)*x^3 + 30030*x^4 + (-10296)*x^5

def mC1 (x : R) : R :=
  (-3640) + 54600*x + (-262080)*x^2 + 546000*x^3 + (-514800)*x^4 + 180180*x^5

def mC2 (x : R) : R :=
  16380 + (-262080)*x + 1310400*x^2 + (-2808000)*x^3 + 2702700*x^4 + (-960960)*x^5

def mC3 (x : R) : R :=
  (-32760) + 546000*x + (-2808000)*x^2 + 6142500*x^3 + (-6006000)*x^4 + 2162160*x^5

def mC4 (x : R) : R :=
  30030 + (-514800)*x + 2702700*x^2 + (-6006000)*x^3 + 5945940*x^4 + (-2162160)*x^5

def mC5 (x : R) : R :=
  (-10296) + 180180*x + (-960960)*x^2 + 2162160*x^3 + (-2162160)*x^4 + 792792*x^5


def wxDifference (x z : R) : R :=
  mC0 x+mC1 x*z+mC2 x*z^2+mC3 x*z^3+mC4 x*z^4+mC5 x*z^5

/-- Check the literal numerator without a division or leading guard. -/
theorem weight_x_divided_difference (x z : R) :
    (z-x)*wxDifference x z=j5 x*j6 z-j6 x*j5 z := by
  simp only [wxDifference,mC0,mC1,mC2,mC3,mC4,mC5,j5,j6]
  ring

#print axioms weight_x_divided_difference

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
