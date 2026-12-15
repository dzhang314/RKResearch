module

public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.GradedProducts
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A paid polynomial test on a represented stage column -/
namespace RKResearch.Certified.Graded

open RKResearch Polynomial

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b v : ι → K} {p j : ℕ} {P H : K[X]}

/-- An ordinary weighted read of a represented stage column against a
clock polynomial equals the corresponding formal integral, when the
order pays for the product. The representation need not be unique. -/
theorem row_mul_evalNodes_eq_primitive (ho : HasOrder p A b)
    (degree : P.natDegree ≤ j) (model : v - evalNodes A P ∈ zeroSpace A j)
    (pay : j + H.natDegree + 1 ≤ p) :
    row b (v * evalNodes A H) = (primitive (P * H)).eval 1 := by
  have pure : (v - evalNodes A P) * evalNodes A H ∈ zeroSpace A (j + H.natDegree) :=
    zeroSpace_mul_treeSpace ho (by omega) model (evalNodes_mem_treeSpace A H le_rfl)
  have quiet : probe A b 0 ((v - evalNodes A P) * evalNodes A H) = 0 :=
    probe_zeroSpace (k := 0) ho (by omega) pure
  rw [sub_mul, map_sub, sub_eq_zero] at quiet
  have degree' := natDegree_mul_le_of_le degree (le_refl H.natDegree)
  have integral := probe_evalNodes ho (P * H) 0 (by omega)
  have eval_prod : evalNodes A (P * H) = evalNodes A P * evalNodes A H := by
    ext i
    simp only [evalNodes_apply, eval_mul, Pi.mul_apply]
  rw [eval_prod] at integral
  simpa only [probe, pow_zero, mul_one, one_mul] using quiet.trans integral

end RKResearch.Certified.Graded
