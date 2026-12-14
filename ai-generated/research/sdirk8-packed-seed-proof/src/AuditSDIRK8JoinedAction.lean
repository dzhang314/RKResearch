module

public import AuditSDIRK8FrontPrefix
public import AuditSDIRK8RearAction

public section

/-! Read the stored prefix through physical clipping, then join its four
actions to the already checked rear actions. No self-adjointness premise. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

private theorem eval_physical_front_entry {K : Type*} [Field K] (y : K)
    (i j : Fin 10) (hi : i.val < 5) :
    qEval (rawBOf tableau i j) y - (if i = j then 1 else 0) =
      if j.val < 5 then qEval (matAt selectedPrefix i.val j.val) y else 0 := by
  rw [eval_rawB_sub_identity]
  by_cases hj : j.val < 5
  · rw [ite_eq_left hj]
    by_cases hij : i.val ≤ j.val
    · have hz : matAt selectedPrefix i.val j.val = [] :=
        prefixRows_upper_empty selectedActions selectedPivotInv ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      rw [strictLower_upper_empty i j hij, hz]
    · have hl : matAt tableau.strictLower i.val j.val = matAt selectedPrefix i.val j.val := by
        simp only [tableau, matAt_mat i.isLt j.isLt, ite_eq_right hij, ite_eq_left hi]
      rw [hl]
  · have hij : i.val ≤ j.val := (Nat.le_of_lt hi).trans (Nat.le_of_not_gt hj)
    have hz : qEval ([] : QP) y = 0 := rfl
    rw [ite_eq_right hj, strictLower_upper_empty i j hij, hz]

/-- The actual first five rows of B minus the identity act as prescribed
on each of the four input columns. The top-right block contributes zero. -/
theorem eval_tableau_front_action {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (i : Fin 10) (hi : i.val < 5) (k : Fin 4) :
    (∑ j : Fin 10, (qEval (rawBOf tableau i j) y - (if i = j then 1 else 0)) *
      qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedActions i.val k.val) y := by
  let v (j : Fin 10) := qEval (rawBOf tableau i j) y - (if i = j then 1 else 0)
  let t (j : Fin 10) := qEval (matAt selectedInputs j.val k.val) y
  have left (j : Fin 5) : v (Fin.castAdd 5 j) = qEval (matAt selectedPrefix i.val j.val) y := by
    have h := eval_physical_front_entry y i (Fin.castAdd 5 j) hi
    rw [Fin.val_castAdd, ite_eq_left j.isLt] at h
    exact h
  have right (j : Fin 5) : v (Fin.natAdd 5 j) = 0 := by
    have hn : ¬ (Fin.natAdd 5 j).val < 5 := Nat.not_lt_of_ge (Nat.le_add_right 5 j.val)
    have h := eval_physical_front_entry y i (Fin.natAdd 5 j) hi
    rw [ite_eq_right hn] at h
    exact h
  change (∑ j : Fin 10, v j*t j) = _
  rw [Fin.sum_univ_add (a := 5) (b := 5)]
  simpa only [left, right, t, Fin.val_castAdd, zero_mul, Finset.sum_const_zero, add_zero] using
    eval_selected_prefix_action root ⟨i.val, hi⟩ k

/-- Entry form of the four prescribed actions of B minus its identity part,
on all ten physical rows at every characteristic-zero selector root. -/
theorem eval_tableau_action {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 10) (k : Fin 4) :
    (∑ j : Fin 10, (qEval (rawBOf tableau i j) y - (if i = j then 1 else 0)) *
      qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedActions i.val k.val) y := by
  by_cases hi : i.val < 5
  · exact eval_tableau_front_action root i hi k
  · exact eval_tableau_rear_action root i (Nat.le_of_not_gt hi) k

end RKResearch.Certified.SDIRK8ACWordWitness
