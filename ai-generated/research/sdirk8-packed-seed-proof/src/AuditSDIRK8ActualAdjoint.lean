module

public import AuditSDIRK8CornerSymmetry
public import AuditSDIRK8LowSymmetry
public import AuditSDIRK8ReflectedPull
public import AuditSDIRK8ActualNodalDefect

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

/-- The normalized primitive is reflected self-adjoint once the constant
double-defect moment vanishes. All pure and single-defect moments used
here are theorems about the actual selected tableau. -/
theorem eval_selected_reflected_primitive_pull
    {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (G0 : (∑ i : Fin 10, qEval (rawWeightOf tableau i) y *
      (qEval (vecAt selectedDefect i.rev.val) y *
        qEval (vecAt selectedDefect i.val) y)) = 0)
    (u v : Fin 10 → K) :
    let w (i : Fin 10) := qEval (rawWeightOf tableau i) y
    let B (i j : Fin 10) := qEval (rawBOf tableau i j) y
    let step (v : Fin 10 → K) (i : Fin 10) := ∑ j : Fin 10, B i j*v j
    let read (u v : Fin 10 → K) := ∑ i : Fin 10, w i*u i.rev*v i
    read u (step v) = read (step u) v := by
  apply eval_selected_reflected_primitive_pull_of_corner root _ u v
  apply eval_selected_corner_symmetric root
  apply eval_selected_low_read_symmetric root _ _ G0
  · exact fun j hj => eval_selected_pure_moments root j (hj.trans (by decide))
  · exact fun j hj => eval_selected_one_defect_moments root j (hj.trans (by decide))

end RKResearch.Certified.SDIRK8ACWordWitness
