module

public import RKCert.ReviewedNative.SDIRK8LegendrePencilInterpolation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open Interpolation

section Scalar
variable {K : Type*} [Field K]

/-- Four times the constant coefficient after shifting the clock
origin to one half; this definition does not divide by two. -/
def centerConstant4 (p : Fin 3→K) : K := 4*p 0+2*p 1+p 2

/-- The linear coefficient after shifting the clock origin to one half. -/
def centerLinear (p : Fin 3→K) : K := p 1+p 2

theorem quadratic_reflection_parity (g h : K) (w : Fin 3→K) :
    centerConstant4 (quadratic true g h w)=centerConstant4 (quadratic false g h w) ∧
    centerLinear (quadratic true g h w)=-centerLinear (quadratic false g h w) ∧
    quadratic true g h w 2=quadratic false g h w 2 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [centerConstant4,centerLinear,quadratic] <;> ring

/-- A common quadratic fit compared with its reflected, scaled
version gives independent even and odd equations. The cancelled
factors are exactly (1-\lambda) and (1+\lambda), respectively. -/
theorem equal_opening_fit_parity (g u lam B : K) (a : Fin 3→K)
    (front : ∀i,coefP false g u i=mass g u*a i+B*coefD false g u i)
    (rear : ∀i,coefP true g u i=lam*mass g u*a i+lam^2*B*coefD true g u i) :
    (lam≠1 → centerConstant4 (coefP false g u)+lam*B*centerConstant4 (coefD false g u)=0 ∧
      coefP false g u 2+lam*B*coefD false g u 2=0) ∧
    (lam≠-1 → centerLinear (coefP false g u)-lam*B*centerLinear (coefD false g u)=0) := by
  let p := coefP false g u
  let d := coefD false g u
  let q := coefP true g u
  let e := coefD true g u
  let m := mass g u
  have pRef : centerConstant4 q=centerConstant4 p ∧ centerLinear q=-centerLinear p ∧ q 2=p 2 :=
    quadratic_reflection_parity g (g*u) (Interpolation.samples g u)
  have dRef : centerConstant4 e=centerConstant4 d ∧ centerLinear e=-centerLinear d ∧ e 2=d 2 :=
    quadratic_reflection_parity g (g*u) (defectSamples u)
  have f (i) : p i=m*a i+B*d i := front i
  have r (i) : q i=lam*m*a i+lam^2*B*e i := rear i
  have f₀ : centerConstant4 p=m*centerConstant4 a+B*centerConstant4 d := by
    unfold centerConstant4
    linear_combination 4*f 0+2*f 1+f 2
  have r₀ : centerConstant4 p=lam*m*centerConstant4 a+lam^2*B*centerConstant4 d := by
    rw [←pRef.1,←dRef.1]
    unfold centerConstant4
    linear_combination 4*r 0+2*r 1+r 2
  have r₂ : p 2=lam*m*a 2+lam^2*B*d 2 := by
    rw [←pRef.2.2,←dRef.2.2]
    exact r 2
  have f₁ : centerLinear p=m*centerLinear a+B*centerLinear d := by
    unfold centerLinear
    linear_combination f 1+f 2
  have r₁ : -centerLinear p=lam*m*centerLinear a-lam^2*B*centerLinear d := by
    rw [←pRef.2.1]
    have h : centerLinear q=lam*m*centerLinear a+lam^2*B*centerLinear e := by
      unfold centerLinear
      linear_combination r 1+r 2
    rw [h,dRef.2.1]
    ring
  constructor
  · intro live
    have nz : 1-lam≠0 := sub_ne_zero.mpr (Ne.symm live)
    have ev₀ : (1-lam)*(centerConstant4 p+lam*B*centerConstant4 d)=0 := by
      linear_combination r₀-lam*f₀
    have ev₂ : (1-lam)*(p 2+lam*B*d 2)=0 := by
      linear_combination r₂-lam*f 2
    exact ⟨(mul_eq_zero.mp ev₀).resolve_left nz,(mul_eq_zero.mp ev₂).resolve_left nz⟩
  · intro live
    have nz : 1+lam≠0 := by
      intro bad
      apply live
      linear_combination bad
    have od : (1+lam)*(centerLinear p-lam*B*centerLinear d)=0 := by
      linear_combination -r₁+lam*f₁
    exact (mul_eq_zero.mp od).resolve_left nz

end Scalar

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
