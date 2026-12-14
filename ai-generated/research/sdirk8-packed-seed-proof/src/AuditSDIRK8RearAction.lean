module
public import AuditSDIRK8ActualBasisInverse
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

/-- The selected middle block acts on the actual first four input columns. -/
theorem eval_middle_fit {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (i : Fin 5) (k : Fin 4) :
    (∑ j : Fin 5, qEval (matAt selectedMiddle i.val j.val) y *
      qEval (matAt selectedInputs j.val k.val) y) =
      qEval (matAt selectedGap i.val k.val) y := by
  have h := eval_basis_inverse_mul_basis root
  exact eval_middle_fit_of_basis_inverse root h (mul_eq_one_comm.mp h) i k

/-- The rear five rows of the actual tableau give the four prescribed actions
at a characteristic-zero selector root, with no middle-block fit hypothesis. -/
theorem eval_tableau_rear_action {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (i : Fin 10) (hi : 5 ≤ i.val) (k : Fin 4) :
    (∑ j : Fin 10, (qEval (rawBOf tableau i j) y - (if i = j then 1 else 0)) *
      qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedActions i.val k.val) y :=
  eval_tableau_rear_action_of_middle_fit root (eval_middle_fit root) i hi k

end RKResearch.Certified.SDIRK8ACWordWitness
