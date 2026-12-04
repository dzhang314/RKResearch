module

public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicExpressions
import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open Polynomial Primitive Interpolation
variable {K : Type*} [Field K]

theorem raw_degrees (g v : K) : (raw₀ g v).natDegree≤6 ∧ (raw₁ g v).natDegree≤6 := by
  have hn : (n v).natDegree≤3:=by unfold n num Primitive.B;compute_degree!
  have hd : (d v).natDegree≤1:=by unfold d den Primitive.B;compute_degree!
  have constant (x : K) : (C x).natDegree≤0:=by simp
  have hc : (clock g).natDegree≤1:=natDegree_mul_le_of_le (constant g)
    (natDegree_add_le_of_le (show (1:K[X]).natDegree≤0 by simp) (show (X:K[X]).natDegree≤1 by simp))
  have piece (k : K[X]) (hk : k.natDegree≤0) (d : ℕ) : (k*(clock g)^d).natDegree≤d := by
    simpa only [Nat.zero_add,Nat.mul_one] using natDegree_mul_le_of_le
      hk (natDegree_pow_le_of_le d hc)
  have hL : (quartic g).natDegree≤4 := natDegree_add_le_of_le
    (natDegree_sub_le_of_le (natDegree_add_le_of_le
      (natDegree_sub_le_of_le (show (1:K[X]).natDegree≤0 by simp)
        (show (20*clock g).natDegree≤1 by simpa only [pow_one] using piece (20:K[X]) (by simp) 1))
      (piece (90:K[X]) (by simp) 2)) (piece (140:K[X]) (by simp) 3)) (piece (70:K[X]) (by simp) 4)
  have hf (a : Fin 3→K) : (poly g a).natDegree≤2:=natDegree_add_le_of_le
    (natDegree_add_le_of_le (constant (a 0)) (natDegree_mul_le_of_le (constant (a 1)) hc))
    (natDegree_mul_le_of_le (constant (a 2)) (natDegree_pow_le_of_le 2 hc))
  have he : (C (mass g v)).natDegree≤0:=by simp
  have f₀ : raw₀ g v=(C (mass g v)*quartic g)*d v*d v-poly g (coefP false g v)*n v*d v:=by
    unfold raw₀ PolynomialSimpleQuotient.quadratic;ring
  have f₁ : raw₁ g v=poly g (coefD false g v)*n v*d v-C (mass g v)*n v*n v:=by
    unfold raw₁ PolynomialSimpleQuotient.quadratic;ring
  rw [f₀,f₁]
  constructor
  · exact natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_mul_le_of_le he hL) hd) hd)
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hf _) hn) hd)
  · exact natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le (hf _) hn) hd)
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le he hn) hn)

/-- Unconditional in the ratios and diagonal, even at rank loss or zero
specializations: these are genuinely polynomials of degree at most three. -/
theorem degrees (g v : K) : (k₀ g v).natDegree≤3 ∧ (k₁ g v).natDegree≤3 := by
  have step (p : K[X]) (h : p.natDegree≤6) :
      (PolynomialSimpleQuotient.strip (0:K) v (2*v) p).natDegree≤3 := by
    unfold PolynomialSimpleQuotient.strip
    rw [natDegree_divByMonic _ (monic_X_sub_C _),natDegree_divByMonic _ (monic_X_sub_C _),
      natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_sub_C]
    omega
  have h:=raw_degrees g v
  exact ⟨step _ h.1,step _ h.2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
