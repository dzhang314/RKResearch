module

public import AuditSDIRK8RearActionJoin
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the actual four-coordinate decoder pivot. The two scalar inverse
slots are already kernel-verified; no new quotient algebra is evaluated. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open LegacyInverse

namespace ConstructorInternal

theorem eval_read_horner {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (p : List QP) (x : QP) :
    qEval (read p x) y = DirectedRatBox.horner (p.map (fun c => qEval c y)) (qEval x y) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change qEval (qadd a (qmul x (read as x))) y =
      qEval a y + qEval x y * DirectedRatBox.horner (as.map (fun c => qEval c y)) (qEval x y)
    simp only [qadd, eval_addQ root, qmul, eval_mulQ root, ih]

theorem eval_rat_singleton {K : Type*} [Field K] (c : ℚ) (y : K) :
    qEval ([c] : QP) y = (c : K) := by
  change (c : K) + y*0 = (c : K)
  simp only [mul_zero, add_zero]

end ConstructorInternal

/-- The literal first four entries of the actual defect column. -/
theorem selectedDefect_at_opening (i : Fin 4) :
    vecAt selectedDefect i.val =
      vecAt #[[1], [-2], [11/5], qneg (qmul (read f aSeed) (vecAt runningRecips 10))] i.val := by
  have hi : i.val < 10 := i.isLt.trans (by decide)
  simp only [selectedDefect, defectColumn, vecAt_vec _ _ _ hi, ite_eq_left i.isLt]

private theorem ell_slot_mul {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval (vecAt runningRecips 10) y * qEval ell y = 1 := by
  have h := eval_constructor_slot_mul root (10 : Fin 12)
  change qEval (vecAt runningRecips 10) y *
    qEval ((allFactors factorHeads.1 factorHeads.2).getD 10 []) y = 1 at h
  have slot : (allFactors factorHeads.1 factorHeads.2).getD 10 [] = ell :=
    constructor_factor_tail (0 : Fin 2)
  rw [slot] at h
  exact h

private theorem delta_slot_mul {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval (vecAt runningRecips 11) y * qEval deltaNumerator y = 1 := by
  have h := eval_constructor_slot_mul root (11 : Fin 12)
  change qEval (vecAt runningRecips 11) y *
    qEval ((allFactors factorHeads.1 factorHeads.2).getD 11 []) y = 1 at h
  have slot : (allFactors factorHeads.1 factorHeads.2).getD 11 [] = deltaNumerator :=
    constructor_factor_tail (1 : Fin 2)
  rw [slot] at h
  exact h

private theorem eval_qneg_mul {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (a b : QP) :
    qEval (qneg (qmul a b)) y = -(qEval a y * qEval b y) := by
  simp only [qneg, eval_qscale, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul,
    qmul, eval_mulQ root]

private theorem cancel_opening_factor {K : Type*} [CommRing K] (e f s : K)
    (h : s * e = 1) : e * (-(f * s)) = -f := by
  rw [mul_neg, mul_left_comm e f s, mul_comm e s, h, mul_one]

private theorem eval_cancel_opening_symbolic {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (e f s g : QP)
    (he : qEval s y * qEval e y = 1) (hg : g = qneg (qmul f s)) :
    qEval e y * qEval g y = -qEval f y :=
  (congrArg (fun v : QP => qEval e y * qEval v y) hg).trans
    ((congrArg (fun v : K => qEval e y * v) (eval_qneg_mul root f s)).trans
      (cancel_opening_factor (qEval e y) (qEval f y) (qEval s y) he))

private theorem selectedDefect_three :
    vecAt selectedDefect 3 = qneg (qmul (read f aSeed) (vecAt runningRecips 10)) := by
  have h := selectedDefect_at_opening (3 : Fin 4)
  change vecAt selectedDefect 3 =
      vecAt #[[1], [-2], [11/5], qneg (qmul (read f aSeed) (vecAt runningRecips 10))] 3 at h
  have h' (p : QP) : vecAt #[[1], [-2], [11/5], p] 3 = p := by rfl
  exact h.trans (h' _)

/-- The actual fourth row is compatible with the three opening cardinals. -/
theorem eval_ell_mul_opening_defect {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval ell y * qEval (vecAt selectedDefect 3) y = -qEval (read f aSeed) y :=
  eval_cancel_opening_symbolic root ell (read f aSeed) (vecAt runningRecips 10)
    (vecAt selectedDefect 3) (ell_slot_mul root) selectedDefect_three

private theorem eval_delta_shape {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval deltaNumerator y =
      -(qEval (read f aSeed) y + qEval ell y * qEval (read h aSeed) y) := by
  simp only [deltaNumerator, qneg, eval_qscale, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul,
    qadd, eval_addQ root, qmul, eval_mulQ root]

/-- The inverse pivot used by the decoder, paired with the exact fourth
coordinate left after subtracting the three-cardinal interpolation. -/
theorem eval_selected_pivot_mul {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval selectedPivotInv y *
      (qEval (vecAt selectedDefect 3) y - qEval (read h aSeed) y) = 1 := by
  have hd : qEval deltaNumerator y =
      qEval ell y * (qEval (vecAt selectedDefect 3) y - qEval (read h aSeed) y) := by
    rw [eval_delta_shape root, mul_sub, eval_ell_mul_opening_defect root]
    ring
  simp only [selectedPivotInv, qmul, eval_mulQ root]
  calc
    _ = qEval (vecAt runningRecips 11) y *
          (qEval ell y * (qEval (vecAt selectedDefect 3) y - qEval (read h aSeed) y)) := by ac_rfl
    _ = 1 := by rw [← hd, delta_slot_mul root]

end RKResearch.Certified.SDIRK8ACWordWitness
