module

public import AuditSDIRK8PhysicalClipping
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Rear action of the actual ten-stage constructor, conditional only on
the four-column action of its middle block. No reflected symmetry is used. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

namespace ConstructorInternal

theorem eval_qscale {K : Type*} [Field K] [CharZero K] (a : ℚ) (p : QP) (y : K) :
    qEval (qscale a p) y = (a : K) * qEval p y := by
  by_cases ha : a = 0
  · subst a
    simp [qscale, qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner]
  · rw [qscale, ite_eq_right ha]
    induction p with
    | nil => simp [qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner]
    | cons b bs ih =>
      change ((a*b : ℚ) : K) + y * qEval (bs.map (fun c => a*c)) y =
        (a : K) * ((b : K) + y * qEval bs y)
      rw [Rat.cast_mul, ih]
      ring

theorem eval_qsub {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (a b : QP) :
    qEval (qsub a b) y = qEval a y - qEval b y := by
  simp only [qsub, qadd, eval_addQ root, qneg, eval_qscale, Rat.cast_neg, Rat.cast_one,
    neg_mul, one_mul, sub_eq_add_neg]

theorem eval_dot_sum {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (n : ℕ) (u v : ℕ → QP) :
    qEval (dot n u v) y = ∑ i : Fin n, qEval (u i.val) y * qEval (v i.val) y := by
  induction n with
  | zero =>
    have h : qEval ([] : QP) y = 0 := rfl
    simpa only [dot, List.range_zero, List.foldl_nil, Fin.sum_univ_zero] using h
  | succ n ih =>
    change qEval ((List.range (n+1)).foldl (fun a i => qadd a (qmul (u i) (v i))) []) y = _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change qEval (qadd (dot n u v) (qmul (u n) (v n))) y = _
    simp only [qadd, eval_addQ root, qmul, eval_mulQ root, ih, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last]

end ConstructorInternal

abbrev selectedGap : ResidueMatrix := mat 5 4 fun i k =>
  qsub (qmul (vecAt tableau.weights (9-i)) (matAt selectedActions (9-i) k))
    (dot 5 (matAt selectedCross i) (fun j => matAt selectedInputs (5+j) k))

abbrev selectedBasis : ResidueMatrix :=
  mat 5 5 fun i j => if j < 4 then matAt selectedInputs i j else if i = 4 then [1] else []

abbrev selectedBasisInv : ResidueMatrix := changeBasisInv selectedInputs selectedPivotInv

abbrev selectedCorner : ResidueMatrix :=
  let k := mm 5 5 4 (tr 5 5 selectedBasis) selectedGap
  mat 5 5 fun i j => if j < 4 then matAt k i j else if i < 4 then matAt k 4 i else xiSeed

abbrev selectedMiddle : ResidueMatrix :=
  mm 5 5 5 (tr 5 5 selectedBasisInv) (mm 5 5 5 selectedCorner selectedBasisInv)

theorem eval_selected_gap {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 5) (k : Fin 4) :
    qEval (matAt selectedGap i.val k.val) y =
      qEval (vecAt tableau.weights (9-i.val)) y * qEval (matAt selectedActions (9-i.val) k.val) y -
        ∑ j : Fin 5, qEval (matAt selectedCross i.val j.val) y *
          qEval (matAt selectedInputs (5+j.val) k.val) y := by
  rw [selectedGap, matAt_mat i.isLt k.isLt, eval_qsub root, qmul, eval_mulQ root, eval_dot_sum root]

theorem eval_tableau_rear_left {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i j : Fin 10)
    (hi : 5 ≤ i.val) (hj : j.val < 5) :
    qEval (rawBOf tableau i j) y - (if i = j then 1 else 0) =
      qEval (vecAt inverseWeightResidues i.val) y *
        qEval (matAt selectedMiddle (9-i.val) j.val) y := by
  rw [eval_rawB_sub_identity]
  have hn : ¬i.val ≤ j.val := by omega
  have h : matAt tableau.strictLower i.val j.val =
      qmul (vecAt inverseWeightResidues i.val) (matAt selectedMiddle (9-i.val) j.val) := by
    simp only [tableau, matAt_mat i.isLt j.isLt, ite_eq_right hn, ite_eq_right (Nat.not_lt.mpr hi),
      ite_eq_left hj]
    unfold inverseWeightResidues
    rfl
  rw [h, qmul, eval_mulQ root]

/-- The literal rear action follows from M*T_head=gap for the actual stored
middle block. The left and clipped right blocks and the inverse weight are
read from tableau, not from a separately defined numerical matrix. -/
theorem eval_tableau_rear_action_of_middle_fit {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0)
    (fit : ∀ (i : Fin 5) (k : Fin 4),
      (∑ j : Fin 5, qEval (matAt selectedMiddle i.val j.val) y *
        qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedGap i.val k.val) y)
    (i : Fin 10) (hi : 5 ≤ i.val) (k : Fin 4) :
    (∑ j : Fin 10, (qEval (rawBOf tableau i j) y - (if i = j then 1 else 0)) *
      qEval (matAt selectedInputs j.val k.val) y) = qEval (matAt selectedActions i.val k.val) y := by
  let r : Fin 5 := ⟨9-i.val, by have h := i.isLt; omega⟩
  let b := qEval (rawWeightOf tableau i) y
  let bi := qEval (vecAt inverseWeightResidues i.val) y
  let N (j : Fin 10) := qEval (rawBOf tableau i j) y - (if i = j then 1 else 0)
  let t (j : Fin 10) := qEval (matAt selectedInputs j.val k.val) y
  let u := ∑ j : Fin 5, qEval (matAt selectedMiddle r.val j.val) y * t (Fin.castAdd 5 j)
  let v := ∑ j : Fin 5, qEval (matAt selectedCross r.val j.val) y * t (Fin.natAdd 5 j)
  let R := qEval (matAt selectedActions i.val k.val) y
  have hr : 9-r.val = i.val := by
    change 9-(9-i.val) = i.val
    have h := i.isLt
    omega
  have left (j : Fin 5) : N (Fin.castAdd 5 j) = bi * qEval (matAt selectedMiddle r.val j.val) y :=
    eval_tableau_rear_left root i (Fin.castAdd 5 j) hi j.isLt
  have right (j : Fin 5) : N (Fin.natAdd 5 j) = bi * qEval (matAt selectedCross r.val j.val) y := by
    have h := eval_tableau_rear_right root i (Fin.natAdd 5 j) hi
      (show 5 ≤ 5+j.val from Nat.le_add_right 5 j.val)
    simpa only [N, bi, r, Fin.val_natAdd, Nat.add_sub_cancel_left] using h
  have hg : qEval (matAt selectedGap r.val k.val) y = b*R-v := by
    have h := eval_selected_gap root r k
    rw [hr] at h
    exact h
  have hu : u = qEval (matAt selectedGap r.val k.val) y := fit r k
  have hbi : bi*b = 1 := by
    simpa only [bi, b, mul_comm] using eval_constructor_weight_mul_inverseWeight root i
  change (∑ j : Fin 10, N j*t j) = R
  calc
    _ = bi*(u+v) := by
      rw [Fin.sum_univ_add (a := 5) (b := 5)]
      simp only [left, right, u, v, mul_add, Finset.mul_sum, mul_assoc]
    _ = R := by rw [hu, hg, sub_add_cancel, ← mul_assoc, hbi, one_mul]

end RKResearch.Certified.SDIRK8ACWordWitness
