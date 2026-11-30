module
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
namespace RKResearch.Certified.Graded

open Polynomial
variable {K : Type*} [Field K]

theorem equal_poly_of_natDegree_lt_finite_grid (M : Finset K) {P Q : K[X]}
    (p : P.natDegree<M.card) (q : Q.natDegree<M.card)
    (values : ∀ a∈M,P.eval a=Q.eval a) : P=Q := by
  apply eq_of_degrees_lt_of_eval_finset_eq M
  · exact degree_le_natDegree.trans_lt (show (P.natDegree:WithBot ℕ)<(M.card:WithBot ℕ)
      from WithBot.coe_lt_coe.mpr p)
  · exact degree_le_natDegree.trans_lt (show (Q.natDegree:WithBot ℕ)<(M.card:WithBot ℕ)
      from WithBot.coe_lt_coe.mpr q)
  · exact values

/-- A genuine fixed-grid multiplier with known degree <=r that
preserves P_r on at least r+2 distinct nodes is constant. -/
theorem finite_bounded_polynomial_multiplier_constant
    (M : Finset K) (r : ℕ) (many : r+1<M.card)
    (F : K[X]) (fdeg : F.natDegree≤r)
    (preserve : ∀ P : K[X],P.natDegree≤r → ∃ Q : K[X],Q.natDegree≤r ∧
      ∀ a∈M,Q.eval a=F.eval a*P.eval a) :
    ∃ κ : K,F=C κ := by
  refine ⟨F.coeff 0,eq_C_of_natDegree_eq_zero ?_⟩
  by_contra off
  have Fn : F≠0 := fun e=>off (by rw [e,natDegree_zero])
  let k := r+1-F.natDegree
  have kr : k≤r := by dsimp [k]; omega
  have ek : F.natDegree+k=r+1 := by dsimp [k]; omega
  let P : K[X] := X^k
  have Pn : P≠0 := pow_ne_zero _ X_ne_zero
  have pd : P.natDegree=k := natDegree_X_pow k
  obtain ⟨Q,qd,eq⟩ := preserve P (pd.trans_le kr)
  have degree : (F*P).natDegree=r+1 := by rw [natDegree_mul Fn Pn,pd,ek]
  have same : Q=F*P := equal_poly_of_natDegree_lt_finite_grid M (by omega)
    (by rw [degree]; exact many) (fun x hx=>by rw [eval_mul]; exact eq x hx)
  rw [same,degree] at qd
  omega

#print axioms finite_bounded_polynomial_multiplier_constant

end RKResearch.Certified.Graded
end
