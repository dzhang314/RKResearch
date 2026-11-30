module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Ring

/-! Scalar rules for the low-degree mixed numerator in the reverse-live
strict SDIRK8 eight-ordinary nine-site chart. -/

@[expose] public section

open scoped BigOperators

namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseLowMixedMoment

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Taking the top coefficient of a paid ordinary cardinal interpolation.
There is no weight, sign, or field division in this step. -/
theorem cardinalTop (p : Polynomial R) (q : ι → Polynomial R)
    (w : ι → R) (n : ℕ)
    (h : p = ∑ i, Polynomial.C (w i) * q i)
    (hq : ∀ i, (q i).coeff n = 1) :
    p.coeff n = ∑ i, w i := by
  rw [h, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, hq, mul_one]

/-- Two ordinary paid defect moments and the signed top cardinal read give
the previously unpaid fifth ordinary mixed moment, and hence this low
numerator's third integral. The variables w are cardinal reads, not
additional ordinary weights. -/
theorem lowMixedMoment (x b h u w : ι → R) (a₀ a₁ τ μ : R)
    (hu : ∀ i, u i = a₀ + a₁ * x i + τ * (x i)^2)
    (hb : ∀ i, b i * h i = μ * w i)
    (h₃ : (∑ i, (b i * h i) * (x i)^3) = 0)
    (h₄ : (∑ i, (b i * h i) * (x i)^4) = 0)
    (hw : (∑ i, w i * (x i)^5) = τ) :
    (∑ i, (b i * h i) * (x i)^3 * u i) = μ * τ^2 := by
  have h₅ : (∑ i, (b i * h i) * (x i)^5) = μ * τ := by
    calc
      _ = ∑ i, μ * (w i * (x i)^5) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hb]
        ring
      _ = _ := by rw [← Finset.mul_sum, hw]
  calc
    _ = ∑ i, (a₀ * ((b i * h i) * (x i)^3) +
        a₁ * ((b i * h i) * (x i)^4) + τ * ((b i * h i) * (x i)^5)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu]
      ring
    _ = a₀ * (∑ i, (b i * h i) * (x i)^3) +
        a₁ * (∑ i, (b i * h i) * (x i)^4) +
        τ * (∑ i, (b i * h i) * (x i)^5) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [h₃, h₄, h₅]; ring

/-- The low numerator therefore cannot be a pure fourth Legendre
polynomial if the reverse numerator is a genuine quadratic. -/
theorem notPureFourth [IsDomain R] (τ μ : R)
    (hτ : τ ≠ 0) (hμ : μ ≠ 0) (hzero : μ * τ^2 = 0) : False :=
  (mul_ne_zero hμ (pow_ne_zero _ hτ)) hzero

/-- Exact tail amplitude reduction before any fourth comparison. The two
endpoint polynomials keep their common true scale symbolically. -/
theorem endpointElimination (sc sx ex ec ux uc k : R) :
    let alpha := 2 * sc * ex - k * sx * ec
    let beta := 2 * sc * ux - k * sx * uc
    let z := uc * ex - ux * ec
    alpha * ux - beta * ex = k * sx * z ∧
      alpha * uc - beta * ec = 2 * sc * z := by
  dsimp
  constructor <;> ring

#print axioms cardinalTop
#print axioms lowMixedMoment
#print axioms notPureFourth
#print axioms endpointElimination
end RKCert.ReviewedNative.SDIRK8QuadraticReverseLowMixedMoment
