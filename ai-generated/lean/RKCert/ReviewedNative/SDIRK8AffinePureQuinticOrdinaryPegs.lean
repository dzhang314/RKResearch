module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8AffinePureQuinticOrdinaryPegs

open scoped BigOperators

/-- At the five true ordinary pegs the cofactor coefficient vector has a
literal monic entry. Its evaluated equations force the augmented determinant
without any independent-column or reduced-clock pivot. -/
theorem detOfMonicRelation {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (a : n → R) (j : n)
    (h₁ : a j=1) (h : ∀ i, ∑ k, a k*A i k=0) : A.det=0 := by
  have hu : (A.updateCol j (fun i => ∑ k, a k • A i k)).det=0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    simpa [smul_eq_mul] using h i
  have hz := (Matrix.det_updateCol_sum A j a).symm.trans hu
  simpa [h₁] using hz

/-- The actual silent-fourth affine relation has nonzero amplitude slope
because its two ordinary tail clocks are genuinely distinct. -/
theorem literalSlope {R : Type*} [CommRing R] [NoZeroDivisors R]
    (x c z k hc hx : R) (hxc : x≠c) (hk : k≠0) (hh : hx≠0)
    (h : (x-z)*hc=k*(c-z)*hx) : hc-k*hx≠0 := by
  intro h₀
  have h₁ : hc=k*hx := sub_eq_zero.mp h₀
  rw [h₁] at h
  have h₂ : (x-c)*(k*hx)=0 := by linear_combination h
  exact (mul_ne_zero (sub_ne_zero.mpr hxc) (mul_ne_zero hk hh)) h₂

end RKCert.ReviewedNative.SDIRK8AffinePureQuinticOrdinaryPegs
