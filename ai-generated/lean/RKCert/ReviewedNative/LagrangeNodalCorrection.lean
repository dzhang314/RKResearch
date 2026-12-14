module

public import Mathlib.LinearAlgebra.Lagrange

public section

/-! A cardinal quadrature read plus a polynomial correction in the
same nodal-denominator coordinates. The correction is read by one
top coefficient, not by a separate family of moment identities. -/
namespace RKResearch.Certified.LagrangeNodalCorrection

open Polynomial
open scoped Polynomial BigOperators

/-- Interpolatory weights modified by a polynomial in nodal-weight
coordinates change the read of f by the top coefficient of f*q.
Both f and f*q must be below the interpolation dimension. -/
theorem read_eq_add_top_coeff {I K : Type*} [DecidableEq I] [Field K]
    (s : Finset I) (x : I → K) (inj : Set.InjOn x s)
    (L : K[X] →ₗ[K] K) (f q : K[X])
    (hf : f.degree < (s.card : WithBot ℕ))
    (hfq : (f*q).degree < (s.card : WithBot ℕ)) :
    (∑ i ∈ s, (L (Lagrange.nodal (s.erase i) x) + q.eval (x i)) *
      Lagrange.nodalWeight s x i * f.eval (x i)) =
      L f + (f*q).coeff (s.card-1) := by
  have cardinal (i : I) (hi : i ∈ s) :
      L (Lagrange.basis s x i) =
        Lagrange.nodalWeight s x i * L (Lagrange.nodal (s.erase i) x) := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi,
      ← smul_eq_C_mul, map_smul, smul_eq_mul]
  have pure :
      (∑ i ∈ s, L (Lagrange.nodal (s.erase i) x) * Lagrange.nodalWeight s x i * f.eval (x i)) =
        L f := by
    calc
      _ = ∑ i ∈ s, L (C (f.eval (x i)) * Lagrange.basis s x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← smul_eq_C_mul, map_smul, smul_eq_mul, cardinal i hi]
        ac_rfl
      _ = L (Lagrange.interpolate s x (fun i => f.eval (x i))) := by
        rw [Lagrange.interpolate_apply, map_sum]
      _ = _ := (congrArg (fun p : K[X] => L p) (Lagrange.eq_interpolate inj hf)).symm
  have correction :
      (∑ i ∈ s, q.eval (x i) * Lagrange.nodalWeight s x i * f.eval (x i)) =
        (f*q).coeff (s.card-1) := by
    calc
      _ = ∑ i ∈ s, (f*q).eval (x i) / ∏ j ∈ s.erase i, (x i-x j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, eval_mul, div_eq_mul_inv]
        ac_rfl
      _ = _ := (Lagrange.coeff_eq_sum inj hfq).symm
  simp only [add_mul, Finset.sum_add_distrib, pure, correction]

end RKResearch.Certified.LagrangeNodalCorrection
