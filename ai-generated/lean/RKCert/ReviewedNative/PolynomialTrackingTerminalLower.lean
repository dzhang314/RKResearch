module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open Matrix
open scoped Matrix BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- A terminal moment rule with a nonzero first moment followed by
r+1 consecutive vanishing high moments needs at least r+2 distinct
nonzero nodes. The origin may be appended for free. -/
theorem terminal_nonzero_nodes_lower (p r : ℕ) (x b : Fin n→K)
    (hx : Function.Injective x) (h0 : ∀ i,x i≠0)
    (hfirst : (∑ i,b i*x i)≠0)
    (hhigh : ∀ j≤r,(∑ i,b i*x i^(p+j))=0) :
    r+2≤n := by
  by_contra! hn
  let u : Fin n→K := fun i=>b i*x i^p
  have hd : IsUnit (vandermonde x).det := by
    rw [det_vandermonde]
    apply IsUnit.prod_iff.mpr
    intro i _
    apply IsUnit.prod_iff.mpr
    intro j hj
    exact (sub_ne_zero.mpr (fun h=> (Finset.mem_Ioi.mp hj).ne (hx h.symm))).isUnit
  have hv : u ᵥ* vandermonde x=0 := by
    funext j
    simp only [vecMul,dotProduct,vandermonde_apply,Pi.zero_apply,u, mul_assoc,←pow_add]
    exact hhigh j.val (by have := j.isLt;omega)
  have hu : u=0 := by
    calc
      u = u ᵥ* (1 : Matrix (Fin n) (Fin n) K) := (vecMul_one u).symm
      _ = u ᵥ* (vandermonde x*(vandermonde x)⁻¹) := by rw [mul_nonsing_inv _ hd]
      _ = 0 := by rw [←vecMul_vecMul,hv,zero_vecMul]
  apply hfirst
  apply Finset.sum_eq_zero
  intro i _
  have h := congrFun hu i
  change b i*x i^p=0 at h
  rw [(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (h0 i)),zero_mul]

end RKResearch.Certified.PolynomialTracking
