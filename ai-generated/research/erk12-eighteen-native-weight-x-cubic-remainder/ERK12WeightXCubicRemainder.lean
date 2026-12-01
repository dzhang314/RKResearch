module
public import ERK12WeightXCubicDividedDiff
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WeightXCubic


noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def cubV (x u : K) : K := -(6/5:K)*x*(u+x)
def cubW (x u : K) : K := (3/10:K)*x^2*u+(2/5:K)*x^3
def cubShape (x u z : K) : K := z^3+u*z^2+cubV x u*z+cubW x u

def multi2 (x : K) : K := mC5 x
def multi1 (x u : K) : K := mC4 x-u*multi2 x
def multi0 (x u : K) : K := mC3 x-u*multi1 x u-cubV x u*multi2 x

private theorem rem_two (x u : K) :
   mC2 x=u*multi0 x u+cubV x u*multi1 x u+cubW x u*multi2 x+(78/5:K)*e0 x u := by
  simp only [multi0,multi1,multi2,cubV,cubW,mC2,mC3,mC4,mC5,e0,e0C0,e0C1,e0C2,e0C3]
  ring

private theorem rem_one (x u : K) :
   mC1 x=cubV x u*multi0 x u+cubW x u*multi1 x u+(13/25:K)*e1 x u := by
  simp only [multi0,multi1,multi2,cubV,cubW,mC1,mC3,mC4,mC5,e1,e1C0,e1C1,e1C2,e1C3]
  ring

private theorem rem_zero (x u : K) :
   mC0 x=cubW x u*multi0 x u+(13/25:K)*e2 x u := by
  simp only [multi0,multi1,multi2,cubV,cubW,mC0,mC3,mC4,mC5,e2,e2C0,e2C1,e2C2,e2C3]
  ring

/-- Whole actual evaluated remainder, with independently small
coefficient checks. The three positive rational scales are exact. -/
theorem weight_x_cubic_evaluated_residual (x u z : K) :
    wxDifference x z =
      cubShape x u z*(multi0 x u+multi1 x u*z+multi2 x*z^2)+
      (78/5:K)*e0 x u*z^2+(13/25:K)*e1 x u*z+(13/25:K)*e2 x u := by
  rw [wxDifference,rem_zero x u,rem_one x u,rem_two x u,cubShape]
  simp only [multi0,multi1,multi2]
  ring

#print axioms weight_x_cubic_evaluated_residual

end
end RKResearch.Certified.Graded.ERK12.WeightXCubic
end
