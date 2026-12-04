module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningOriginalProfile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open RKResearch ShiftedWords Interpolation DelayedRatio Opening RegularClock.FrontClock
open RegularClock.FrontClock.Split337

variable {K : Type*} [Field K] [CharZero K]

/-- The parity equations apply before any condition on the carrier. -/
theorem even_odd_of_other_scale {g u lam co : K} {a : Fin 3→K}
    (front : ∀i,coefP false g u i=mass g u*a i+co*coefD false g u i)
    (rear : ∀i,coefP true g u i=lam*mass g u*a i+lam^2*co*coefD true g u i)
    (ng : g≠0) (nu : u≠0) (n₂ : u-2≠0)
    (k : feed u≠0) (bb : beta u≠0) (jj : cubic u≠0)
    (hp : lam≠1) (hm : lam≠-1) :
    tensorRead g u evenData=0 ∧ tensorRead g u oddData=0 := by
  have parity := equal_opening_fit_parity g u lam co a front rear
  obtain ⟨e,f⟩ := parity.1 hp
  have o := parity.2 hm
  have pc : centerConstant4 (coefP false g u)=-lam*co*centerConstant4 (coefD false g u) := by
    linear_combination e
  have p₂ : coefP false g u 2=-lam*co*coefD false g u 2 := by
    linear_combination f
  have po : centerLinear (coefP false g u)=lam*co*centerLinear (coefD false g u) := sub_eq_zero.mp o
  have eScale := even_parity_scale g u
  rw [pc,p₂] at eScale
  have eZero : (feed u*beta u^3*cubic u)*16*g*u^4*Split337.tensorRead g u evenData=0 := by
    linear_combination -eScale
  have oScale := odd_parity_scale g u
  rw [po,p₂] at oScale
  have oZero : (feed u*beta u^3*cubic u)*8*u^4*(u-2)*Split337.tensorRead g u oddData=0 := by
    linear_combination -oScale
  have known : feed u*beta u^3*cubic u≠0 := mul_ne_zero (mul_ne_zero k (pow_ne_zero _ bb)) jj
  have nl := mul_ne_zero (mul_ne_zero (mul_ne_zero known (by norm_num : (16:K)≠0)) ng) (pow_ne_zero 4 nu)
  have nr := mul_ne_zero (mul_ne_zero (mul_ne_zero known (by norm_num : (8:K)≠0)) (pow_ne_zero 4 nu)) n₂
  have e' := (mul_eq_zero.mp eZero).resolve_left nl
  have o' := (mul_eq_zero.mp oZero).resolve_left nr
  exact ⟨e',o'⟩

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The necessary equations all come from the same original tableau. -/
theorem actual_regular_other_profile (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (off : carrier g (F.t/g)≠0) (f : Fit F) (hp : f.lam≠1) (hm : f.lam≠-1) :
    tensorRead g (F.t/g) evenData=0 ∧ tensorRead g (F.t/g) oddData=0 ∧
        regularValue g (F.t/g)=0 := by
  have w := actual_front_opening_guards F o lo ng hd dirty
  have rear := f.rear
  rw [shared] at rear
  obtain ⟨hE,hO⟩ := even_odd_of_other_scale f.front rear ng w.u0 w.u2 w.k w.beta w.chi hp hm
  exact ⟨hE,hO,actual_regular_discriminant_zero F o lo ng hd shared off⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
