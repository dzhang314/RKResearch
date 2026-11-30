module

public import D13DensityAlgebra
public import D13SelectedRoot

/-! Binds the recovered real Jacobi root to the actual constructed
quartic density, without assuming any quartic root or physical row. -/

@[expose] public section
namespace RKResearch.Certified.Graded.DIRK13Density

open Polynomial
open scoped Polynomial Matrix

noncomputable section

def Xsite (x : D13RationalRoot.V8) (i : Fin 6) : ℝ :=
  D13RationalRoot.s x * D13RationalRoot.clock x i

private theorem eval_jac5 (x : ℝ) : jac5.eval x=D13RationalRoot.J5 x := by
  norm_num [jac5,pOf,j5c,D13RationalRoot.J5,eval_finsetSum,eval_mul,eval_pow,Fin.sum_univ_succ]
  <;> ring

private theorem eval_jac6 (x : ℝ) : jac6.eval x=D13RationalRoot.J6 x := by
  norm_num [jac6,pOf,j6c,D13RationalRoot.J6,eval_finsetSum,eval_mul,eval_pow,Fin.sum_univ_succ]
  <;> ring

/-- The density recovered from the exact real root pays all six
polynomial degrees for the original signed prescribed-site weights. -/
theorem actual_density_through_six (x : D13RationalRoot.V8) (S : D13RationalRoot.SelectedRoot x)
    (q : P) (d : q.natDegree≤6) :
    densMoment (density (Xsite x) (D13RationalRoot.physicalWeight x)) q=
      quad (D13RationalRoot.physicalWeight x) (Xsite x) q := by
  apply density_through_six _ _ _ _ q d
  · simpa only [quad_apply,eval_jac5,Xsite] using S.jacobi5Zero
  · simpa only [quad_apply,eval_jac6,Xsite] using S.jacobi6Zero

#print axioms actual_density_through_six

end
end RKResearch.Certified.Graded.DIRK13Density
