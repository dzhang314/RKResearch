module

public import RKCert.ReviewedNative.CenteredMomentsDegreeNine
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.FinCases

public section

namespace RKResearch.Certified.CenteredMoments

open scoped BigOperators

private theorem evenReadIndex (k : Fin 5) :
    2 * k.val < 10 ∧ (2 * k.val) % 2 = 0 ∧
      2 * k.val + 1 < 10 ∧ (2 * k.val + 1) % 2 ≠ 0 ∧
      2520 / (2 * k.val + 1) = 8 * (315 / (2 * k.val + 1)) := by
  fin_cases k <;> decide +kernel

/-- A linear factor times an even polynomial of degree at most eight
has a centered moment read involving only the five even coefficients.
The integer scale is kept in the identity, so no cancellation is needed. -/
theorem cleared_centered_affine_even_power
    {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (L : R →ₗ[K] K) (x : R) (z t : K)
    (moments : ∀ j : Fin 10,
      L (x ^ j.val) = ((2520 / (j.val + 1) : Nat) : K) * z ^ j.val)
    (f : Fin 5 → K) :
    let u : R := (2 : K) • x - algebraMap K R z
    L ((u + algebraMap K R t) * (∑ k : Fin 5, f k • u ^ (2 * k.val))) =
      8 * t * (∑ k : Fin 5, ((315 / (2 * k.val + 1) : Nat) : K) * f k * z ^ (2 * k.val)) := by
  let u : R := (2 : K) • x - algebraMap K R z
  change L ((u + algebraMap K R t) * (∑ k : Fin 5, f k • u ^ (2 * k.val))) = _
  simp only [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rcases evenReadIndex k with ⟨heBound, heParity, hoBound, hoParity, hScale⟩
  have he : L (u ^ (2 * k.val)) =
      (8 : K) * ((315 / (2 * k.val + 1) : Nat) : K) * z ^ (2 * k.val) := by
    have hr := cleared_centered_power L x z moments ⟨2 * k.val, heBound⟩
    change L (u ^ (2 * k.val)) =
      (if (2 * k.val) % 2 = 0 then
        ((2520 / (2 * k.val + 1) : Nat) : K) * z ^ (2 * k.val) else 0) at hr
    rw [ite_eq_left heParity, hScale, Nat.cast_mul] at hr
    exact hr
  have ho : L (u ^ (2 * k.val + 1)) = 0 := by
    have hr := cleared_centered_power L x z moments ⟨2 * k.val + 1, hoBound⟩
    change L (u ^ (2 * k.val + 1)) =
      (if (2 * k.val + 1) % 2 = 0 then
        ((2520 / (2 * k.val + 1 + 1) : Nat) : K) * z ^ (2 * k.val + 1) else 0) at hr
    rw [ite_eq_right hoParity] at hr
    exact hr
  have hTerm :
      (u + algebraMap K R t) * (f k • u ^ (2 * k.val)) =
        f k • u ^ (2 * k.val + 1) + t • (f k • u ^ (2 * k.val)) := by
    rw [add_mul, Algebra.mul_smul_comm (f k) u (u ^ (2 * k.val)),
      ← pow_succ' u (2 * k.val), ← Algebra.smul_def t (f k • u ^ (2 * k.val))]
  simp only [hTerm, map_add, L.map_smul, ho, smul_zero, zero_add, he]
  simp only [smul_eq_mul, mul_assoc]
  let q : K := ((315 / (2 * k.val + 1) : Nat) : K)
  let v : K := z ^ (2 * k.val)
  change t * (f k * (8 * (q * v))) = 8 * (t * (q * (f k * v)))
  rw [mul_left_comm (f k) (8 : K) (q * v), mul_left_comm t (8 : K) (f k * (q * v)),
    mul_left_comm (f k) q v]

end RKResearch.Certified.CenteredMoments
