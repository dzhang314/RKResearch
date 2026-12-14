module

public import AuditSDIRK8ActualDecodeAction
public import AuditSDIRK8ClockDistinct
import all AuditSDIRK8ActualDecodeAction
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

public section

/-! The literal cubic numerator of the selected defect column. The first
four rows use the interpolated values directly; later rows divide by a
signed head L. No numerical evaluation of the selector root is needed. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue
open Polynomial
open scoped Polynomial BigOperators

private def defectHead : ResidueVector :=
  #[[1],[-2],[11/5],qneg (qmul (read f aSeed) (vecAt runningRecips 10))]

private def rawDefectP3 (u : QP) : QP :=
  dot 3 (fun j => qmul (vecAt defectHead j) (vecAt factorHeads.2 j)) (fun j => read (card j) u)

private def rawOpeningCubic (u : QP) : QP :=
  prodQ P 28 ((List.range 3).map (fun j => qsub u (vecAt clocks j)))

private def rawRearProduct : QP :=
  prodQ P 28 ((List.range 6).map (fun j => qsub aSeed (vecAt clocks (4+j))))

private def rawOpeningInverse : QP := qmul (vecAt runningRecips 3) rawRearProduct

private def rawDefectCorrection : QP :=
  qmul (qsub (qmul (vecAt defectHead 3) (vecAt factorHeads.2 3)) (rawDefectP3 aSeed))
    rawOpeningInverse

private def rawDefectNumerator (u : QP) : QP :=
  qadd (rawDefectP3 u) (qmul rawDefectCorrection (rawOpeningCubic u))

section Field
variable {K : Type*} [Field K] {y : K}

private noncomputable def cardPoly (y : K) (i : Fin 3) : K[X] :=
  ∑ j : Fin 3, C (cCoef y i j) * X^j.val

private noncomputable def defectP3 (y : K) : K[X] :=
  ∑ j : Fin 3, C (qEval (vecAt defectHead j.val) y *
    qEval (vecAt factorHeads.2 j.val) y) * cardPoly y j

private noncomputable def openingCubic (y : K) : K[X] :=
  Lagrange.nodal Finset.univ (fun j : Fin 3 => qEval (vecAt clocks j.val) y)

/-- Cubic numerator actually used by the defect column before its stage
denominators are applied. -/
noncomputable def selectedDefectNumerator (y : K) : K[X] :=
  defectP3 y + C (qEval rawDefectCorrection y) * openingCubic y

private theorem cardPoly_degree (y : K) (i : Fin 3) : (cardPoly y i).natDegree ≤ 2 := by
  unfold cardPoly
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact (natDegree_X_pow_le j.val).trans (Nat.le_of_lt_succ j.isLt)

theorem selectedDefectNumerator_degree (y : K) : (selectedDefectNumerator y).natDegree ≤ 3 := by
  have hp : (defectP3 y).natDegree ≤ 2 := by
    unfold defectP3
    refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact cardPoly_degree y j
  have ha : (openingCubic y).natDegree = 3 := by
    simp only [openingCubic, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
  unfold selectedDefectNumerator
  refine (natDegree_add_le _ _).trans (max_le (hp.trans (by decide)) (natDegree_mul_le.trans ?_))
  simp only [natDegree_C, zero_add, ha, le_refl]

variable [CharZero K]

private theorem card_read_sum (root : eval P y = 0) (i : Fin 3) (u : QP) :
    qEval (read (card i.val) u) y =
      ∑ j : Fin 3, stageRow (qEval u y) (0 : K) j.castSucc * cCoef y i j := by
  fin_cases i <;> exact eval_read_three root u 0 _ _ _

private theorem eval_cardPoly_read (root : eval P y = 0) (i : Fin 3) (u : QP) :
    (cardPoly y i).eval (qEval u y) = qEval (read (card i.val) u) y := by
  rw [card_read_sum root i u, cardPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : stageRow (qEval u y) (0 : K) j.castSucc = qEval u y ^ j.val := by
    fin_cases j <;> simp [stageRow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, hj]
  exact mul_comm _ _

private theorem eval_cardPoly_opening (root : eval P y = 0) (j i : Fin 3) :
    (cardPoly y j).eval (qEval (vecAt clocks i.val) y) = if j = i then 1 else 0 := by
  have hx : qEval (vecAt clocks i.val) y = ((![1,4,7] : Fin 3 → ℚ) i : K) := by
    fin_cases i <;> exact eval_rat_singleton _ _
  rw [eval_cardPoly_read root, card_read_sum root, hx]
  fin_cases j <;> fin_cases i <;>
    norm_num [Fin.sum_univ_three, cCoef_eq, stageRow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]

private theorem eval_rawDefectP3 (root : eval P y = 0) (u : QP) :
    qEval (rawDefectP3 u) y = (defectP3 y).eval (qEval u y) := by
  rw [rawDefectP3, eval_dot_sum root]
  simp only [qmul, eval_mulQ root, defectP3, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_cardPoly_read root]

private theorem eval_rawOpeningCubic (root : eval P y = 0) (u : QP) :
    qEval (rawOpeningCubic u) y = (openingCubic y).eval (qEval u y) := by
  rw [rawOpeningCubic, eval_prodQ root, openingCubic, Lagrange.eval_nodal, Fin.prod_univ_def]
  simp only [List.map_map, Function.comp_def, eval_qsub root]; rfl

private theorem eval_opening_inverse (root : eval P y = 0) :
    (openingCubic y).eval (qEval aSeed y) * qEval rawOpeningInverse y = 1 := by
  have paid := LegacyInverse.eval_constructor_slot_mul root (3 : Fin 12)
  change qEval (vecAt runningRecips 3) y *
    qEval ((allFactors factorHeads.1 factorHeads.2).getD 3 []) y = 1 at paid
  have hslot : (allFactors factorHeads.1 factorHeads.2).getD 3 [] = vecAt factorHeads.1 3 :=
    LegacyInverse.constructor_factor_D (3 : Fin 5)
  rw [hslot] at paid
  have hD := LegacyRead.eval_legacy_D_eq_clock_product root (3 : Fin 5)
  change qEval (vecAt factorHeads.1 3) y =
    (((List.range 10).erase 3).map (fun j =>
      qEval aSeed y - qEval (vecAt clocks j) y)).prod at hD
  have cut : (List.range 10).erase 3 = List.range 3 ++ (List.range 6).map (fun j => 4+j) := by
    decide +kernel
  rw [cut, List.map_append, List.prod_append, List.map_map] at hD
  have hfront : (openingCubic y).eval (qEval aSeed y) =
      ((List.range 3).map (fun j => qEval aSeed y-qEval (vecAt clocks j) y)).prod := by
    rw [← eval_rawOpeningCubic root, rawOpeningCubic, eval_prodQ root]
    simp only [List.map_map, Function.comp_def, eval_qsub root]
  have hrear : qEval rawRearProduct y =
      ((List.range 6).map (fun j => qEval aSeed y-qEval (vecAt clocks (4+j)) y)).prod := by
    rw [rawRearProduct, eval_prodQ root]
    simp only [List.map_map, Function.comp_def, eval_qsub root]
  have hp : qEval (vecAt factorHeads.1 3) y =
      (openingCubic y).eval (qEval aSeed y) * qEval rawRearProduct y := by
    simpa only [hfront, hrear, Function.comp_def] using hD
  rw [rawOpeningInverse, qmul, eval_mulQ root]
  calc
    _ = qEval (vecAt runningRecips 3) y *
          ((openingCubic y).eval (qEval aSeed y) * qEval rawRearProduct y) := by ac_rfl
    _ = 1 := by rw [← hp, paid]

private theorem eval_rawDefectNumerator (root : eval P y = 0) (u : QP) :
    qEval (rawDefectNumerator u) y = (selectedDefectNumerator y).eval (qEval u y) := by
  simp only [rawDefectNumerator, qadd, eval_addQ root, qmul, eval_mulQ root, eval_rawDefectP3 root,
    eval_rawOpeningCubic root, selectedDefectNumerator, eval_add, eval_mul, eval_C]

private theorem eval_numerator_first_three (root : eval P y = 0) (i : Fin 3) :
    (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) =
      qEval (vecAt defectHead i.val) y * qEval (vecAt factorHeads.2 i.val) y := by
  have ha : (openingCubic y).eval (qEval (vecAt clocks i.val) y) = 0 :=
    Lagrange.eval_nodal_at_node (v := fun j : Fin 3 => qEval (vecAt clocks j.val) y) (Finset.mem_univ i)
  simp only [selectedDefectNumerator, eval_add, eval_mul, eval_C, ha, mul_zero, add_zero,
    defectP3, Polynomial.eval_finsetSum, eval_cardPoly_opening root, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem eval_numerator_fourth (root : eval P y = 0) :
    (selectedDefectNumerator y).eval (qEval aSeed y) =
      qEval (vecAt defectHead 3) y * qEval (vecAt factorHeads.2 3) y := by
  have h := eval_opening_inverse root
  have hc : qEval rawDefectCorrection y =
      (qEval (vecAt defectHead 3) y * qEval (vecAt factorHeads.2 3) y -
        (defectP3 y).eval (qEval aSeed y)) * qEval rawOpeningInverse y := by
    simp only [rawDefectCorrection, qmul, eval_mulQ root, eval_qsub root, eval_rawDefectP3 root]
  simp only [selectedDefectNumerator, eval_add, eval_mul, eval_C, hc]
  rw [mul_assoc, mul_comm (qEval rawOpeningInverse y), h, mul_one,
    add_comm ((defectP3 y).eval (qEval aSeed y)), sub_add_cancel]

/-- The numerator interpolates the four actual opening coordinates times
their literal head L factors. No division by a defect value is needed. -/
theorem eval_defectNumerator_opening (root : eval P y = 0) (i : Fin 4) :
    (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) =
      qEval (vecAt selectedDefect i.val) y * qEval (vecAt factorHeads.2 i.val) y := by
  have h := selectedDefect_at_opening i
  change vecAt selectedDefect i.val = vecAt defectHead i.val at h
  rw [h]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact eval_numerator_fourth root
  · exact eval_numerator_first_three root j

private theorem defect_later_read (i : Fin 10) (hi : ¬ i.val < 4) :
    vecAt selectedDefect i.val = qmul (rawDefectNumerator (vecAt clocks i.val))
      (if i.val < 5 then vecAt runningRecips (5+headIndex i.val)
       else qneg (vecAt runningRecips (5+headIndex i.val))) := by
  simp only [selectedDefect, defectColumn, vecAt_vec _ _ _ i.isLt, ite_eq_right hi,
    vecAt_vec _ _ _ (by decide : (3 : ℕ) < 5), vecAt_vec _ _ _ (headIndex_lt_five i)]
  rfl

/-- On later slots the constructor uses the cubic numerator and the literal
signed reciprocal of the weight factor. The fifth physical slot is head. -/
theorem eval_defect_later (root : eval P y = 0) (i : Fin 10) (hi : ¬ i.val < 4) :
    qEval (vecAt selectedDefect i.val) y =
      (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) *
        (if i.val < 5 then qEval (vecAt runningRecips (5+headIndex i.val)) y
         else -qEval (vecAt runningRecips (5+headIndex i.val)) y) := by
  rw [defect_later_read i hi, qmul, eval_mulQ root, eval_rawDefectNumerator root,
    apply_ite (fun p : QP => qEval p y)]
  simp only [qneg, eval_qscale, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]

end Field

end RKResearch.Certified.SDIRK8ACWordWitness
