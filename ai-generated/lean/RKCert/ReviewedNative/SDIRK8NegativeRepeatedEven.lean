module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityActual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open RKResearch Interpolation DelayedRatio Opening RegularClock.FrontClock
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The negative unit scale pays a vanishing even determinant and
identifies the top quadratic fit coefficient before any division.
No repeated-carrier hypothesis is needed here. -/
theorem negative_even_and_p2 (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (f : Fit F) (negative : f.lam=-1) :
    Split337.tensorRead g (F.t/g) evenData=0 ∧
      coefP false g (F.t/g) 2=f.co*coefD false g (F.t/g) 2 := by
  let u := F.t/g
  have guards := actual_front_opening_guards F o lo ng hd dirty
  have rear := f.rear
  rw [shared] at rear
  have h := (equal_opening_fit_parity g u f.lam f.co f.a f.front rear).1
    (by rw [negative];norm_num)
  rw [negative] at h
  have pcenter : centerConstant4 (coefP false g u)=f.co*centerConstant4 (coefD false g u) := by
    linear_combination h.1
  have p₂ : coefP false g u 2=f.co*coefD false g u 2 := by linear_combination h.2
  have E := even_parity_scale g u
  rw [pcenter,p₂] at E
  have ez : (feed u*beta u^3*cubic u)*16*g*u^4*Split337.tensorRead g u evenData=0 := by
    linear_combination -E
  have live :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero guards.k
      (pow_ne_zero 3 guards.beta)) guards.chi) (by norm_num : (16:K)≠0)) ng)
      (pow_ne_zero 4 guards.u0)
  exact ⟨(mul_eq_zero.mp ez).resolve_left live,p₂⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
