module

public import AuditSDIRK8DecoderPivot
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact row observations for the existing input and action arrays.
In physical row four the vector lies in the span of the three guides:
the only extra scalar needed is the already certified opening cancellation. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

def normalizedInputProfile {K : Type*} [Semiring K] (x g : K) : Fin 4 → K :=
  ![1,x,x*x,g]

/-- The input-square coordinate is an independent argument at the raw read step. -/
def normalizedActionProfile {K : Type*} [Field K] (x u g : K) : Fin 4 → K :=
  let a := ((1/2 : ℚ) : K)*(3-x)
  ![x-1, ((1/2 : ℚ) : K)*(u+g)-x, ((1/3 : ℚ) : K)*(x*u+(x+a)*g)-u, (a-1)*g]

private def rawInput (x g : QP) : ResidueVector := #[[1], x, qmul x x, g]

private def rawSlope (x : QP) : QP := qscale (1/2) (qsub [3] x)

private def rawAction (x u g : QP) : ResidueVector :=
  let a := rawSlope x
  #[qsub x [1], qsub (qscale (1/2) (qadd u g)) x,
    qsub (qscale (1/3) (qadd (qmul x u) (qmul (qadd x a) g))) u,
    qmul (qsub a [1]) g]

private theorem input_row_read (i : Fin 10) :
    selectedInputs.getD i.val #[] = rawInput (vecAt clocks i.val) (vecAt selectedDefect i.val) :=
  rangeMapAt _ _ _ _ i.isLt

private theorem action_row_read (T : ResidueMatrix) (i : Fin 10) :
    (actionRows T).getD i.val #[] =
      rawAction (matAt T i.val 1) (matAt T i.val 2) (matAt T i.val 3) :=
  rangeMapAt _ _ _ _ i.isLt

private theorem raw_action_of_input (T : ResidueMatrix) (i : Fin 10) (x g : QP)
    (hi : T.getD i.val #[] = rawInput x g) :
    (actionRows T).getD i.val #[] = rawAction x (qmul x x) g := by
  have h : rawAction (vecAt (rawInput x g) 1) (vecAt (rawInput x g) 2)
      (vecAt (rawInput x g) 3) = rawAction x (qmul x x) g := rfl
  exact (action_row_read T i).trans
    ((congrArg (fun r => rawAction (vecAt r 1) (vecAt r 2) (vecAt r 3)) hi).trans h)

section Read
variable {K : Type*} [Field K] [CharZero K] {y : K}

private theorem eval_qadd_at (root : IntegerPolyRootReplay.eval P y = 0) (a b : QP) :
    qEval (qadd a b) y = qEval a y + qEval b y := eval_addQ root 28 a b

private theorem eval_qmul_at (root : IntegerPolyRootReplay.eval P y = 0) (a b : QP) :
    qEval (qmul a b) y = qEval a y * qEval b y := eval_mulQ root 28 a b

private theorem eval_raw_input (root : IntegerPolyRootReplay.eval P y = 0)
    (x g : QP) (k : Fin 4) :
    qEval (vecAt (rawInput x g) k.val) y = normalizedInputProfile (qEval x y) (qEval g y) k := by
  fin_cases k
  · exact eval_one
  · rfl
  · exact eval_qmul_at root x x
  · rfl

private theorem eval_raw_action (root : IntegerPolyRootReplay.eval P y = 0)
    (x u g : QP) (k : Fin 4) :
    qEval (vecAt (rawAction x u g) k.val) y =
      normalizedActionProfile (qEval x y) (qEval u y) (qEval g y) k := by
  have ha : qEval (rawSlope x) y = ((1/2 : ℚ) : K)*(3-qEval x y) := by
    simp only [rawSlope, eval_qscale, eval_qsub root, eval_rat_singleton, Rat.cast_ofNat]
  fin_cases k
  · change qEval (qsub x [1]) y = qEval x y - 1
    rw [eval_qsub root, eval_one]
  · change qEval (qsub (qscale (1/2) (qadd u g)) x) y =
      ((1/2 : ℚ) : K)*(qEval u y + qEval g y) - qEval x y
    rw [eval_qsub root, eval_qscale, eval_qadd_at root]
  · change qEval (qsub (qscale (1/3)
        (qadd (qmul x u) (qmul (qadd x (rawSlope x)) g))) u) y =
      ((1/3 : ℚ) : K)*(qEval x y*qEval u y +
        (qEval x y+((1/2 : ℚ) : K)*(3-qEval x y))*qEval g y) - qEval u y
    rw [eval_qsub root, eval_qscale]
    simp only [eval_qadd_at root, eval_qmul_at root, ha]
  · change qEval (qmul (qsub (rawSlope x) [1]) g) y =
      (((1/2 : ℚ) : K)*(3-qEval x y)-1)*qEval g y
    rw [eval_qmul_at root, eval_qsub root, ha, eval_one]

private theorem eval_normalized_raw_action (root : IntegerPolyRootReplay.eval P y = 0)
    (x g : QP) (k : Fin 4) :
    qEval (vecAt (rawAction x (qmul x x) g) k.val) y =
      normalizedActionProfile (qEval x y) (qEval x y*qEval x y) (qEval g y) k :=
  (eval_raw_action root x (qmul x x) g k).trans
    (congrArg (fun u => normalizedActionProfile (qEval x y) u (qEval g y) k)
      (eval_qmul_at root x x))

theorem eval_selected_input_profile (root : IntegerPolyRootReplay.eval P y = 0)
    (i : Fin 10) (k : Fin 4) :
    qEval (matAt selectedInputs i.val k.val) y =
      normalizedInputProfile (qEval (vecAt clocks i.val) y) (qEval (vecAt selectedDefect i.val) y) k :=
  (congrArg (fun r : ResidueVector => qEval (vecAt r k.val) y) (input_row_read i)).trans
    (eval_raw_input root _ _ k)

theorem eval_selected_action_profile (root : IntegerPolyRootReplay.eval P y = 0)
    (i : Fin 10) (k : Fin 4) :
    qEval (matAt selectedActions i.val k.val) y =
      normalizedActionProfile (qEval (vecAt clocks i.val) y)
        (qEval (vecAt clocks i.val) y*qEval (vecAt clocks i.val) y)
        (qEval (vecAt selectedDefect i.val) y) k :=
  (congrArg (fun r : ResidueVector => qEval (vecAt r k.val) y)
    (raw_action_of_input selectedInputs i _ _ (input_row_read i))).trans
    (eval_normalized_raw_action root _ _ k)

private def openingMoment (r : Fin 4 → K) : K :=
  r 0*((18/5 : ℚ) : K) + r 1*((-3 : ℚ) : K) + r 2*((2/5 : ℚ) : K)

private def openingCubic (x : K) : K :=
  ((-18 : ℚ) : K) + x*(((33 : ℚ) : K) + x*(((-19/2 : ℚ) : K) + x*((2/3 : ℚ) : K)))

private def openingLine (x : K) : K := ((17/6 : ℚ) : K)*x - 9

private theorem eval_opening_moment (root : IntegerPolyRootReplay.eval P y = 0) (r : ResidueVector) :
    qEval (dot 3 (vecAt r) (fun i => h.getD i [])) y =
      openingMoment (fun k => qEval (vecAt r k.val) y) := by
  rw [eval_dot_sum root, Fin.sum_univ_three]
  change qEval (vecAt r 0) y*qEval ([18/5] : QP) y +
    qEval (vecAt r 1) y*qEval ([-3] : QP) y + qEval (vecAt r 2) y*qEval ([2/5] : QP) y = _
  simp only [eval_rat_singleton, openingMoment]
  rfl

private theorem eval_opening_cubic (root : IntegerPolyRootReplay.eval P y = 0) (x : QP) :
    qEval (read f x) y = openingCubic (qEval x y) := by
  rw [eval_read_horner root]
  simp only [f, List.map_cons, List.map_nil, DirectedRatBox.horner, eval_rat_singleton,
    mul_zero, add_zero, openingCubic]

private theorem eval_opening_line (root : IntegerPolyRootReplay.eval P y = 0) (x : QP) :
    qEval (qsub (qscale (17/6) x) [9]) y = openingLine (qEval x y) := by
  simp only [eval_qsub root, eval_qscale, eval_rat_singleton, Rat.cast_ofNat, openingLine]

private theorem opening_mismatch (x g : K) :
    let r := normalizedActionProfile x (x*x) g
    (5 : K)*(r 3 - openingMoment r) = -openingCubic x - openingLine x*g := by
  change (5 : K)*(((((1/2 : ℚ) : K)*(3-x)-1)*g) -
    ((x-1)*((18/5 : ℚ) : K) + (((1/2 : ℚ) : K)*(x*x+g)-x)*((-3 : ℚ) : K) +
      (((1/3 : ℚ) : K)*(x*(x*x)+(x+((1/2 : ℚ) : K)*(3-x))*g)-x*x)*((2/5 : ℚ) : K))) =
    -openingCubic x - openingLine x*g
  norm_num [openingCubic, openingLine, Rat.cast_div, Rat.cast_neg]
  ring

private theorem compatible_of_action_profile (root : IntegerPolyRootReplay.eval P y = 0)
    (r : ResidueVector) (x g : QP)
    (hr : ∀ k : Fin 4, qEval (vecAt r k.val) y =
      normalizedActionProfile (qEval x y) (qEval x y*qEval x y) (qEval g y) k)
    (cancel : qEval (qsub (qscale (17/6) x) [9]) y * qEval g y = -qEval (read f x) y) :
    qEval (vecAt r 3) y = qEval (dot 3 (vecAt r) (fun i => h.getD i [])) y := by
  let R := normalizedActionProfile (qEval x y) (qEval x y*qEval x y) (qEval g y)
  have hc : openingLine (qEval x y)*qEval g y = -openingCubic (qEval x y) :=
    (congrArg (fun c : K => c*qEval g y) (eval_opening_line root x)).symm.trans
      (cancel.trans (congrArg (fun c : K => -c) (eval_opening_cubic root x)))
  have hm : (5 : K)*(R 3-openingMoment R) =
      -openingCubic (qEval x y) - openingLine (qEval x y)*qEval g y :=
    opening_mismatch _ _
  have h5 : (5 : K) ≠ 0 := by norm_num
  have hg : R 3 = openingMoment R := by
    rw [hc, sub_self] at hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h5)
  calc
    _ = R 3 := hr (3 : Fin 4)
    _ = openingMoment R := hg
    _ = _ := (congrArg openingMoment (funext hr)).symm.trans (eval_opening_moment root r).symm

/-- The fourth prescribed action row has zero decoder correction at every
selector root. No other stage or lower-block fit is used. -/
theorem eval_fourth_prefix_compatible (root : IntegerPolyRootReplay.eval P y = 0) :
    let r := selectedActions.getD 3 #[]
    qEval (vecAt r 3) y = qEval (dot 3 (vecAt r) (fun i => h.getD i [])) y :=
  compatible_of_action_profile root (selectedActions.getD 3 #[]) aSeed (vecAt selectedDefect 3)
    (eval_selected_action_profile root (3 : Fin 10)) (eval_ell_mul_opening_defect root)

end Read
end RKResearch.Certified.SDIRK8ACWordWitness
