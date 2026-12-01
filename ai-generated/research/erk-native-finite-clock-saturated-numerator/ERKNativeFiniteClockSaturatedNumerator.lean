module
public import ERKNativeFiniteClockFactors

@[expose] public section
namespace RKResearch.Certified.Graded
open Polynomial
open scoped Classical
variable {K : Type*} [Field K]

/-- At saturation of the true polynomial degree, a vanishing
numerator has only one scalar parameter. The zero numerator
is included. -/
theorem finite_clock_saturated_numerator_eq_scalar
    (B : Finset K) (P : K[X]) (room : P.natDegree≤B.card)
    (zeros : ∀ x∈B,P.eval x=0) :
    ∃ k : K,∀ x : K,P.eval x=(finiteClockFactors B).eval x*k := by
  obtain ⟨G,Gd,eq⟩ := finite_clock_factors_divide_paid_polynomial B P (s:=0)
    (by rwa [Nat.add_zero]) zeros
  have g0 : G.natDegree=0 := Nat.le_antisymm Gd (Nat.zero_le _)
  refine ⟨G.coeff 0,fun x=>?_⟩
  have only : G.eval x=G.coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_eq_zero g0]
    rw [eval_C]
  rw [eq,eval_mul,only]

#print axioms finite_clock_saturated_numerator_eq_scalar
end RKResearch.Certified.Graded
end
