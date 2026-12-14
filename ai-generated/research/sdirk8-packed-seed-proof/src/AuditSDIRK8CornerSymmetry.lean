module

public import AuditSDIRK8LeadingCornerSymmetry

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private theorem selectedCorner_last_mirrored (i : Fin 5) :
    matAt selectedCorner i.val 4 = matAt selectedCorner 4 i.val := by
  by_cases hi : i.val < 4
  · have h4 : (4 : ℕ) < 5 := by decide
    simp only [selectedCorner, matAt_mat i.isLt h4, matAt_mat h4 i.isLt,
      ite_eq_right (lt_irrefl (4 : ℕ)), ite_eq_left hi]
  · have h : i.val = 4 :=
      Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi)
    rw [h]

/-- The last row and column of Q were mirrored literally, so symmetry of its
leading block implies symmetry of the complete stored corner. -/
theorem eval_selected_corner_symmetric {K : Type _} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (low :
      let T (i : Fin 10) (j : Fin 4) := qEval (matAt selectedInputs i.val j.val) y
      let S (i : Fin 10) (j : Fin 4) := qEval (rawWeightOf tableau i.rev) y *
        qEval (matAt selectedActions i.rev.val j.val) y
      ∀ k l : Fin 4, (∑ i, T i k*S i l) = ∑ i, T i l*S i k)
    (i j : Fin 5) :
    qEval (matAt selectedCorner i.val j.val) y =
      qEval (matAt selectedCorner j.val i.val) y := by
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · exact eval_selected_leading_corner_symmetric root low ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have h : j.val = 4 :=
        Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_gt hj)
      rw [h]
      exact congrArg (fun q : QP => qEval q y) (selectedCorner_last_mirrored i)
  · have h : i.val = 4 :=
      Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi)
    rw [h]
    exact (congrArg (fun q : QP => qEval q y) (selectedCorner_last_mirrored j)).symm

end RKResearch.Certified.SDIRK8ACWordWitness
