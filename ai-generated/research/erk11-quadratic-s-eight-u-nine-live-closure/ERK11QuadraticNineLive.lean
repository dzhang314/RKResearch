module

/-! Cleared scalar cores in the real s=8, u=9, v=11 closure. -/@[expose] public section
namespace RKResearch.ERK11QuadraticNineLive
open Lean.Grind

theorem clearedNorm {R : Type} [CommRing R]
    (d q t a b x : R) (hφ : d*x*x-q*x+t=0) (hG : a+b*x=0) :
    d*a*a+q*a*b+t*b*b=0 := by
  have h : d*a*a+q*a*b+t*b*b =
      (d*a+q*b-d*b*x)*(a+b*x)+b*b*(d*x*x-q*x+t) := by grind
  rw [h,hφ,hG]
  grind

def originKernel {R : Type} [CommRing R] (x : R) : R :=
  36-630*x+3360*x^2-7560*x^3+7560*x^4-2772*x^5

theorem shiftedLegendreKernel {R : Type} [CommRing R] (x : R) :
    originKernel x = 1-3*(2*x-1)+5*(6*x^2-6*x+1)
      -7*(20*x^3-30*x^2+12*x-1)+9*(70*x^4-140*x^3+90*x^2-20*x+1)
      -11*(252*x^5-630*x^4+560*x^3-210*x^2+30*x-1) := by
  unfold originKernel
  grind

theorem originKernelEndpoints {R : Type} [CommRing R] :
    originKernel (0 : R) = 36 ∧ originKernel (1 : R) = -6 := by
  unfold originKernel
  constructor <;> grind

def scaledG {R : Type} [CommRing R] (x h v l m c : R) : R :=
  (1-x)*(l*(1-v)*(v-h)+((1-h)*m*c-l*(1-v))*(x-h))

theorem scaledGValues {R : Type} [CommRing R] (h v l m c : R) :
    scaledG 1 h v l m c = 0 ∧
    scaledG h h v l m c = (1-h)*(1-v)*(v-h)*l ∧
    scaledG v h v l m c = (1-h)*(1-v)*(v-h)*m*c := by
  unfold scaledG
  constructor
  · grind
  · constructor <;> grind

end RKResearch.ERK11QuadraticNineLive
#print axioms RKResearch.ERK11QuadraticNineLive.clearedNorm
#print axioms RKResearch.ERK11QuadraticNineLive.shiftedLegendreKernel
#print axioms RKResearch.ERK11QuadraticNineLive.originKernelEndpoints
#print axioms RKResearch.ERK11QuadraticNineLive.scaledGValues
