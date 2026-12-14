module

public import AuditSDIRK8DecoderPivot
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! The actual decoder recovers each four-coordinate row on the first four
physical input rows. The three cardinal columns are read from their existing
lists; the fourth correction is justified by the checked selector pivot. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped BigOperators

section Field
variable {K : Type*} [Field K] [CharZero K] {y : K}

private def stageRow (x g : K) : Fin 4 → K := ![1, x, x^2, g]
private def guide (i : Fin 3) : Fin 4 → K :=
  (![stageRow (1 : K) 1, stageRow 4 (-2), stageRow 7 (11/5)] : Fin 3 → Fin 4 → K) i

private def hCoef (y : K) (j : Fin 3) : K := qEval (h.getD j.val []) y
private def cCoef (y : K) (i j : Fin 3) : K := qEval ((card i.val).getD j.val []) y
private def rowValue (y : K) (r : ResidueVector) (k : Fin 4) : K := qEval (vecAt r k.val) y
private def input4 (y : K) (i k : Fin 4) : K := qEval (matAt selectedInputs i.val k.val) y

private def rowMoment (y : K) (r : Fin 4 → K) : K :=
  ∑ j : Fin 3, r j.castSucc * hCoef y j

private def cardinal (y : K) (r : Fin 4 → K) (i : Fin 3) : K :=
  ∑ j : Fin 3, r j.castSucc * cCoef y i j

private def projected (y : K) (r : Fin 4 → K) : Fin 4 → K :=
  Fin.lastCases (rowMoment y r) (fun j => r j.castSucc)

omit [CharZero K] in
private theorem hCoef_eq (j : Fin 3) :
    hCoef y j = ((![18/5, -3, 2/5] : Fin 3 → ℚ) j : K) := by
  fin_cases j <;> exact eval_rat_singleton _ _

omit [CharZero K] in
private theorem cCoef_eq (i j : Fin 3) :
    cCoef y i j = ((![![28/18,-11/18,1/18], ![-7/9,8/9,-1/9], ![4/18,-5/18,1/18]] :
      Fin 3 → Fin 3 → ℚ) i j : K) := by
  fin_cases i <;> fin_cases j <;> exact eval_rat_singleton _ _

private theorem cardinal_coefficient_moment (j : Fin 3) (k : Fin 4) :
    (∑ i : Fin 3, cCoef y i j * guide i k) =
      Fin.lastCases (hCoef y j) (fun l => if j=l then 1 else 0) k := by
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [Fin.lastCases_last]
    fin_cases j <;>
      norm_num [Fin.sum_univ_three, cCoef_eq, hCoef_eq, guide, stageRow,
        Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]
  · rw [Fin.lastCases_castSucc]
    fin_cases j <;> fin_cases l <;>
      norm_num [Fin.sum_univ_three, cCoef_eq, guide, stageRow,
        Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]

private theorem cardinal_recovers (r : Fin 4 → K) (k : Fin 4) :
    (∑ i : Fin 3, cardinal y r i * guide i k) = projected y r k := by
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, r j.castSucc * (cCoef y i j * guide i k) := by
      simp only [cardinal, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin 3, r j.castSucc * (∑ i : Fin 3, cCoef y i j * guide i k) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = projected y r k := by
      simp only [cardinal_coefficient_moment]
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [projected, Fin.lastCases_last, rowMoment]
      · simp only [projected, Fin.lastCases_castSucc, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem eval_input4 (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 4) :
    input4 y i = stageRow (qEval (vecAt clocks i.val) y) (qEval (vecAt selectedDefect i.val) y) := by
  have hi : i.val < 10 := i.isLt.trans (by decide)
  have hr : selectedInputs.getD i.val #[] =
      #[[1], vecAt clocks i.val, qmul (vecAt clocks i.val) (vecAt clocks i.val),
        vecAt selectedDefect i.val] := rangeMapAt _ _ _ _ hi
  funext k
  change qEval (vecAt (selectedInputs.getD i.val #[]) k.val) y = _
  rw [hr]
  fin_cases k
  · exact eval_one
  · rfl
  · change qEval (qmul (vecAt clocks i.val) (vecAt clocks i.val)) y = (qEval (vecAt clocks i.val) y)^2
    rw [qmul, eval_mulQ root, pow_two]
  · rfl

private theorem eval_input4_guide (root : IntegerPolyRootReplay.eval P y = 0) (i : Fin 3) :
    input4 y i.castSucc = guide i := by
  rw [eval_input4 root]
  fin_cases i
  · have hx : vecAt clocks 0 = ([1] : QP) := rfl
    have hg : vecAt selectedDefect 0 = ([1] : QP) := selectedDefect_at_opening (0 : Fin 4)
    change stageRow (qEval (vecAt clocks 0) y) (qEval (vecAt selectedDefect 0) y) = stageRow 1 1
    rw [hx, hg, eval_one]
  · have hx : vecAt clocks 1 = ([4] : QP) := rfl
    have hg : vecAt selectedDefect 1 = ([-2] : QP) := selectedDefect_at_opening (1 : Fin 4)
    change stageRow (qEval (vecAt clocks 1) y) (qEval (vecAt selectedDefect 1) y) = stageRow 4 (-2)
    simp only [hx, hg, eval_rat_singleton, Rat.cast_ofNat, Rat.cast_neg]
  · have hx : vecAt clocks 2 = ([7] : QP) := rfl
    have hg : vecAt selectedDefect 2 = ([11/5] : QP) := selectedDefect_at_opening (2 : Fin 4)
    change stageRow (qEval (vecAt clocks 2) y) (qEval (vecAt selectedDefect 2) y) = stageRow 7 (11/5)
    simp only [hx, hg, eval_rat_singleton, Rat.cast_ofNat, Rat.cast_div]

private theorem eval_input4_last (root : IntegerPolyRootReplay.eval P y = 0) :
    input4 y (Fin.last 3) = stageRow (qEval aSeed y) (qEval (vecAt selectedDefect 3) y) :=
  eval_input4 root (Fin.last 3)

private theorem eval_read_three (root : IntegerPolyRootReplay.eval P y = 0)
    (x : QP) (g : K) (a b c : QP) :
    qEval (read [a,b,c] x) y =
      ∑ j : Fin 3, stageRow (qEval x y) g j.castSucc * qEval (([a,b,c] : List QP).getD j.val []) y := by
  rw [eval_read_horner root, Fin.sum_univ_three]
  change qEval a y + qEval x y * (qEval b y + qEval x y * (qEval c y + qEval x y * 0)) =
    1*qEval a y + qEval x y*qEval b y + (qEval x y)^2*qEval c y
  ring

private theorem eval_read_cardinal (root : IntegerPolyRootReplay.eval P y = 0) (g : K) (i : Fin 3) :
    qEval (read (card i.val) aSeed) y = cardinal y (stageRow (qEval aSeed y) g) i := by
  fin_cases i <;> exact eval_read_three root aSeed g _ _ _

private theorem eval_read_moment (root : IntegerPolyRootReplay.eval P y = 0) (g : K) :
    qEval (read h aSeed) y = rowMoment y (stageRow (qEval aSeed y) g) :=
  eval_read_three root aSeed g _ _ _

end Field

private theorem decode_at_index (r : ResidueVector) (d : QP) (j : Fin 4) :
    vecAt (decode r d) j.val = Fin.lastCases (lastSelector r d) (fun i =>
      qsub (dot 3 (vecAt r) (fun k => (card i.val).getD k []))
        (qmul (lastSelector r d) (read (card i.val) aSeed))) j := by
  let v := lastSelector r d
  let u := vec 3 fun i =>
    qsub (dot 3 (vecAt r) (fun k => (card i).getD k [])) (qmul v (read (card i) aSeed))
  have hs : u.size = 3 := by
    simp only [u, vec, List.size_toArray, List.length_map, List.length_range]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last]
    change vecAt (u.push v) 3 = v
    have hr : vecAt (u.push v) u.size = v := by
      simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
    simpa only [hs] using hr
  · simp only [Fin.lastCases_castSucc]
    change vecAt (u.push v) i.val = _
    have hi : i.val < u.size := by simpa only [hs] using i.isLt
    have hr : vecAt (u.push v) i.val = vecAt u i.val := by
      simp only [vecAt, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
    rw [hr]
    exact vecAt_vec _ _ _ i.isLt

section Symbolic

variable {K : Type*} [Field K] [CharZero K] {y : K}

private theorem eval_last_selector (root : IntegerPolyRootReplay.eval P y = 0)
    (r : ResidueVector) (d : QP) :
    qEval (lastSelector r d) y =
      (rowValue y r (Fin.last 3) - rowMoment y (rowValue y r)) * qEval d y := by
  simp only [lastSelector, qmul, eval_mulQ root, eval_qsub root, eval_dot_sum root,
    rowValue, rowMoment, hCoef, Fin.val_last, Fin.val_castSucc]

private theorem eval_decode_head (root : IntegerPolyRootReplay.eval P y = 0)
    (r : ResidueVector) (d : QP) (g : K) (i : Fin 3) :
    qEval (vecAt (decode r d) i.castSucc.val) y =
      cardinal y (rowValue y r) i -
        ((rowValue y r (Fin.last 3) - rowMoment y (rowValue y r)) * qEval d y) *
          cardinal y (stageRow (qEval aSeed y) g) i := by
  have hcard : qEval (dot 3 (vecAt r) (fun j => (card i.val).getD j [])) y =
      cardinal y (rowValue y r) i :=
    eval_dot_sum root 3 (vecAt r) (fun j => (card i.val).getD j [])
  calc
    _ = cardinal y (rowValue y r) i -
          qEval (lastSelector r d) y * qEval (read (card i.val) aSeed) y := by
      rw [decode_at_index, Fin.lastCases_castSucc, eval_qsub root, qmul, eval_mulQ root, hcard]
    _ = _ := congrArg₂ (fun v w : K => cardinal y (rowValue y r) i - v*w)
      (eval_last_selector root r d) (eval_read_cardinal root g i)

private theorem eval_decode_tail (root : IntegerPolyRootReplay.eval P y = 0)
    (r : ResidueVector) (d : QP) :
    qEval (vecAt (decode r d) (Fin.last 3).val) y =
      (rowValue y r (Fin.last 3) - rowMoment y (rowValue y r)) * qEval d y := by
  rw [decode_at_index, Fin.lastCases_last, eval_last_selector root]

omit [CharZero K] in
private theorem stageRow_last (a g : K) : stageRow a g (Fin.last 3) = g := rfl

private theorem pivot_of_read (root : IntegerPolyRootReplay.eval P y = 0) (d g : QP)
    (h : qEval d y * (qEval g y - qEval (read ConstructorInternal.h aSeed) y) = 1) :
    qEval d y * (stageRow (qEval aSeed y) (qEval g y) (Fin.last 3) -
      rowMoment y (stageRow (qEval aSeed y) (qEval g y))) = 1 :=
  (congrArg₂ (fun x m : K => qEval d y * (x-m))
    (stageRow_last (qEval aSeed y) (qEval g y))
    (eval_read_moment root (qEval g y)).symm).trans h

/-- The projection onto the guides plus the fourth contribution recovers
the given row. This algebra takes only symbolic field-valued inputs. -/
private theorem decode_recovers_symbolic (u t : Fin 4 → K) (d : K)
    (taps : Fin 4 → K) (rows : Fin 4 → Fin 4 → K)
    (hp : d * (t (Fin.last 3) - rowMoment y t) = 1)
    (hh : ∀ i : Fin 3, taps i.castSucc = cardinal y u i -
      ((u (Fin.last 3) - rowMoment y u) * d) * cardinal y t i)
    (hl : taps (Fin.last 3) = (u (Fin.last 3) - rowMoment y u) * d)
    (hg : ∀ i : Fin 3, rows i.castSucc = guide i)
    (ht : rows (Fin.last 3) = t) (k : Fin 4) :
    (∑ i : Fin 4, taps i * rows i k) = u k := by
  let v := (u (Fin.last 3)-rowMoment y u)*d
  have hv : v*(t (Fin.last 3)-rowMoment y t) = u (Fin.last 3)-rowMoment y u := by
    dsimp only [v]
    rw [mul_assoc, hp, mul_one]
  rw [Fin.sum_univ_castSucc]
  calc
    _ = (∑ i : Fin 3, (cardinal y u i - v*cardinal y t i)*guide i k) + v*t k := by
      simp only [hh, hl, hg, ht, v]
    _ = projected y u k - v*projected y t k + v*t k := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, cardinal_recovers]
    _ = u k := by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [projected, Fin.lastCases_last]
        calc
          _ = rowMoment y u + v*(t (Fin.last 3)-rowMoment y t) := by ring
          _ = _ := by rw [hv]; ring
      · simp only [projected, Fin.lastCases_castSucc]
        ring

private theorem eval_decode_action_of_reads (root : IntegerPolyRootReplay.eval P y = 0)
    (T : ResidueMatrix) (r : ResidueVector) (d g : QP)
    (hp : qEval d y * (qEval g y - qEval (read h aSeed) y) = 1)
    (hh : ∀ i : Fin 3,
      (fun k : Fin 4 => qEval (matAt T i.castSucc.val k.val) y) = guide i)
    (hl : (fun k : Fin 4 => qEval (matAt T 3 k.val) y) =
      stageRow (qEval aSeed y) (qEval g y)) (k : Fin 4) :
    (∑ i : Fin 4, qEval (vecAt (decode r d) i.val) y *
      qEval (matAt T i.val k.val) y) = qEval (vecAt r k.val) y :=
  decode_recovers_symbolic (rowValue y r) (stageRow (qEval aSeed y) (qEval g y)) (qEval d y)
    (fun i => qEval (vecAt (decode r d) i.val) y)
    (fun i j => qEval (matAt T i.val j.val) y)
    (pivot_of_read root d g hp) (eval_decode_head root r d (qEval g y))
    (eval_decode_tail root r d) hh hl k

end Symbolic

/-- Each raw decoder row reproduces all four observed coordinates when
applied to the actual first four physical input rows. -/
theorem eval_actual_decode_action {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (r : ResidueVector) (k : Fin 4) :
    (∑ i : Fin 4, qEval (vecAt (decode r selectedPivotInv) i.val) y *
      qEval (matAt selectedInputs i.val k.val) y) = qEval (vecAt r k.val) y :=
  eval_decode_action_of_reads root selectedInputs r selectedPivotInv (vecAt selectedDefect 3)
    (eval_selected_pivot_mul root) (eval_input4_guide root) (eval_input4_last root) k

end RKResearch.Certified.SDIRK8ACWordWitness
