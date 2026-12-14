module

public import Mathlib.LinearAlgebra.Lagrange

public section

namespace RKResearch.Certified
open Polynomial
open scoped BigOperators Polynomial

/-- A weighted nodal sum sees only the top interpolation coefficient. -/
theorem sum_nodalWeight_eq_top_coeff {ι K : Type*} [DecidableEq ι] [Field K]
    (s : Finset ι) (x : ι → K) (inj : Set.InjOn x s) (p : K[X])
    (h : p.degree < (s.card : WithBot ℕ)) :
    (∑ i ∈ s, Lagrange.nodalWeight s x i * p.eval (x i)) =
      p.coeff (s.card - 1) := by
  simpa only [Lagrange.nodalWeight, ← Finset.prod_inv_distrib, div_eq_mul_inv, mul_comm]
    using (Lagrange.coeff_eq_sum inj h).symm

/-- A quadratic fit to the five squared clocks pays both even reflected
moments at once. The common scale does not need to be invertible. -/
theorem two_even_moments_of_quadratic_fit {K : Type*} [Field K]
    (s v : Fin 5 → K) (hs : Function.Injective s)
    (scale : K) (q : K[X]) (hq : q.natDegree ≤ 2) (hv : ∀ i, v i = q.eval (s i)) :
    (∑ i : Fin 5, scale * Lagrange.nodalWeight Finset.univ s i * v i) = 0 ∧
    (∑ i : Fin 5, scale * Lagrange.nodalWeight Finset.univ s i * (s i * v i)) = 0 := by
  have annihilate (p : K[X]) (hp : p.natDegree ≤ 3) :
      (∑ i : Fin 5, scale * Lagrange.nodalWeight Finset.univ s i * p.eval (s i)) = 0 := by
    have hdeg : p.degree < ((Finset.univ : Finset (Fin 5)).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (degree_le_of_natDegree_le hp).trans_lt (WithBot.coe_lt_coe.mpr (by decide))
    have h := sum_nodalWeight_eq_top_coeff Finset.univ s hs.injOn p hdeg
    rw [Finset.card_univ, Fintype.card_fin, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (by decide))] at h
    simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]
  refine ⟨?_, ?_⟩
  · simpa only [hv] using annihilate q (hq.trans (by decide))
  · have hXq : (X*q).natDegree ≤ 3 :=
      natDegree_mul_le.trans (by simpa only [natDegree_X] using Nat.add_le_add_left hq 1)
    simpa only [eval_mul, eval_X, hv] using annihilate (X*q) hXq

end RKResearch.Certified
