module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityScales
public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open Interpolation DelayedRatio Opening RegularClock.FrontClock

variable {K : Type*} [Field K] [CharZero K]

theorem exclude_other_scales {g u lam co : K} {a : Fin 3→K}
    (front : ∀i,coefP false g u i=mass g u*a i+co*coefD false g u i)
    (rear : ∀i,coefP true g u i=lam*mass g u*a i+lam^2*co*coefD true g u i)
    (ng : g≠0) (nu : u≠0) (n₂ : u-2≠0)
    (k : feed u≠0) (bb : beta u≠0) (jj : cubic u≠0)
    (D0 : Split337.carrier g u=0) : lam=1 ∨ lam=-1 := by
  by_cases hp : lam=1
  · exact Or.inl hp
  by_cases hm : lam=-1
  · exact Or.inr hm
  exfalso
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
  have h := primitive_parity_identity g u
  simp only [D0,e',o',mul_zero,add_zero] at h
  have nc : (parityCertificateConstant:K)≠0 := Int.cast_ne_zero.mpr (by decide)
  exact (mul_ne_zero nc (pow_ne_zero _ n₂)) h.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
