module

public import AuditSDIRK8CondensedK
public import AuditSDIRK8LegacyLFromHeadQ
public import AuditSDIRK8DefectCubic
import all AuditSDIRK8CenteredMomentSemantic
import all AuditSDIRK8LegacyL
import all AuditSDIRK8DecoderPivot
import all AuditSDIRK8ActualDecodeAction
import all AuditSDIRK8DefectCubic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

/-! The cleared cubic read is a scalar expression over the already verified
selector leaves. Its four reduced coefficients and terminal observations
are separate arithmetic checks. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CondensedCubic

open ConstructorInternal (clocks ell factorHeads read vecAt eval_rat_singleton)
open IntegerGuard (D Dlambda ad atClock)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval denominator_ne_zero)
open scoped BigOperators

def headScale (K : Type*) [CommRing K] : K :=
  161280*(13 : K)^8*(Dlambda : K)*(D : K)

def headL {K : Type*} [CommRing K] (y : K) (i : Fin 5) : K :=
  CenteredF.headCenter y i * (CenteredF.headQ i).read y

def vanishing {K : Type*} [CommRing K] (d t : K) : K :=
  (t-d)*(t-4*d)*(t-7*d)

def quadratic {K : Type*} [CommRing K] (d l0 l1 l2 t : K) : K :=
  5*l0*((t-4*d)*(t-7*d)) + 20*l1*((t-d)*(t-7*d)) + 11*l2*((t-d)*(t-4*d))

/-- A shared Horner spelling. Only three of the four coefficients multiply
by the normalized K; the cubic coefficient is the correction itself. -/
theorem cubic_horner {K : Type*} [CommRing K] (d k r l0 l1 l2 t : K) :
    k*quadratic d l0 l1 l2 t + r*vanishing d t =
      (k*((140*l0+140*l1+44*l2)*d^2)-28*d^3*r) +
      t*((-k*((55*l0+160*l1+55*l2)*d)+39*d^2*r) +
      t*((k*(5*l0+20*l1+11*l2)-12*d*r)+t*r)) := by
  unfold quadratic vanishing
  ring

private def guide {K : Type*} [CommRing K] (d t : K) : K :=
  18*d^2 - 15*d*t + 2*t^2

def clearedN {K : Type*} [CommRing K] (y : K) : K :=
  PrimitiveF.deltaValue.read y + PrimitiveF.ellValue.read y * guide (D : K) (eval ad y)

/-- Evaluate the shared integer cubic at a cleared clock. -/
def scaledCubicRead {K : Type*} [CommRing K] (y t : K) : K :=
  let d := (D : K)
  let e := PrimitiveF.ellValue.read y
  let u := quadratic d (headL y 0) (headL y 1) (headL y 2)
  CondensedK.clearedK.read y * u t +
    54*(18*clearedN y*headL y 3 - e*u (eval ad y))*vanishing d t

private theorem normalize_head {K : Type*} [Field K]
    (d d' dl l q : K) (hd : d = 13*d') (hne : d ≠ 0)
    (h : (161280*d^9*dl)*l = d'^8*q) :
    q = (161280*(13 : K)^8*dl*d)*l := by
  have hp : (13 : K)^8*d'^8 = d^8 := by rw [hd, mul_pow]
  have hc : d^8*((161280*(13 : K)^8*dl*d)*l) = d^8*q := calc
    _ = (13 : K)^8*((161280*d^9*dl)*l) := by ring
    _ = _ := by rw [h, ← mul_assoc, hp]
  exact (mul_left_cancel₀ (pow_ne_zero 8 hne) hc).symm

private abbrev literalL {K : Type*} [Field K] (y : K) (i : Fin 5) : K :=
  qEval (vecAt factorHeads.2 i.val) y

theorem eval_headL {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    headL y i = headScale K * qEval (vecAt factorHeads.2 i.val) y := by
  exact normalize_head (D : K) (CenteredF.dInt : K) (Dlambda : K) _ _
    CenteredF.D_read (Nat.cast_ne_zero.mpr (denominator_ne_zero ([1/13] ++ aSeed ++ mSeed)))
    ((CenteredF.eval_legacy_L_from_headQ root i).trans (mul_left_comm _ _ _))

private theorem card_reads {K : Type*} [Field K] [CharZero K] (y t : K) :
    (cardPoly y 0).eval t = (t-4)*(t-7)/18 ∧
    (cardPoly y 1).eval t = -((t-1)*(t-7))/9 ∧
    (cardPoly y 2).eval t = (t-1)*(t-4)/18 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cardPoly, Fin.sum_univ_three, cCoef_eq] <;>
    norm_num [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] <;> ring

private theorem quadratic_cards {K : Type*} [Field K] [CharZero K] (l0 l1 l2 t : K) :
    (90 : K)*(1*l0*((t-4)*(t-7)/18) +
      (-2)*l1*(-((t-1)*(t-7))/9) + (11/5)*l2*((t-1)*(t-4)/18)) =
      quadratic 1 l0 l1 l2 t := by
  unfold quadratic
  ring

private theorem eval_quadratic_cards {K : Type*} [Field K] [CharZero K] (y t : K) :
    (90 : K)*(defectP3 y).eval t = quadratic 1 (literalL y 0) (literalL y 1) (literalL y 2) t := by
  have h0 : qEval (vecAt defectHead 0) y = (1 : K) := IntegerPolyRootReplay.RationalResidue.eval_one
  have h1 : qEval (vecAt defectHead 1) y = (-2 : K) := by
    change qEval [(-2 : ℚ)] y = _
    simpa only [Rat.cast_neg, Rat.cast_ofNat] using (eval_rat_singleton (-2 : ℚ) y)
  have h2 : qEval (vecAt defectHead 2) y = (11/5 : K) := by
    change qEval [(11/5 : ℚ)] y = _
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (eval_rat_singleton (11/5 : ℚ) y)
  have hc := card_reads y t
  rw [defectP3, Polynomial.eval_finsetSum, Fin.sum_univ_three]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, hc.1, hc.2.1, hc.2.2]
  change (90 : K) *
    (qEval (vecAt defectHead 0) y * literalL y 0 * ((t-4)*(t-7)/18) +
     qEval (vecAt defectHead 1) y * literalL y 1 * (-((t-1)*(t-7))/9) +
     qEval (vecAt defectHead 2) y * literalL y 2 * ((t-1)*(t-4)/18)) = _
  rw [h0, h1, h2]
  exact quadratic_cards (literalL y 0) (literalL y 1) (literalL y 2) t

private theorem quadratic_restore {K : Type*} [CommRing K] (d e l0 l1 l2 t : K) :
    quadratic d (e*l0) (e*l1) (e*l2) (d*t) = e*d^2*quadratic 1 l0 l1 l2 t := by
  unfold quadratic
  ring

private theorem eval_quadratic {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (t : K) :
    quadratic (D : K) (headL y 0) (headL y 1) (headL y 2) ((D : K)*t) =
      headScale K*(D : K)^2*(90*(defectP3 y).eval t) := by
  rw [eval_headL root 0, eval_headL root 1, eval_headL root 2, eval_quadratic_cards y t]
  exact quadratic_restore _ _ _ _ _ _

private theorem vanishing_restore {K : Type*} [CommRing K] (d t : K) :
    vanishing d (d*t) = d^3*vanishing 1 t := by unfold vanishing; ring

private theorem opening_read {K : Type*} [Field K] [CharZero K] (y t : K) :
    (openingCubic y).eval t = vanishing 1 t := by
  have h0 : qEval (vecAt clocks 0) y = (1 : K) := IntegerPolyRootReplay.RationalResidue.eval_one
  have h1 : qEval (vecAt clocks 1) y = (4 : K) := by
    change qEval [(4 : ℚ)] y = _
    simpa only [Rat.cast_ofNat] using (eval_rat_singleton (4 : ℚ) y)
  have h2 : qEval (vecAt clocks 2) y = (7 : K) := by
    change qEval [(7 : ℚ)] y = _
    simpa only [Rat.cast_ofNat] using (eval_rat_singleton (7 : ℚ) y)
  rw [openingCubic, Lagrange.eval_nodal, Fin.prod_univ_three]
  change (t-qEval (vecAt clocks 0) y)*(t-qEval (vecAt clocks 1) y)*
    (t-qEval (vecAt clocks 2) y) = vanishing 1 t
  simp only [h0, h1, h2, vanishing, mul_one]

private theorem cubic_read {K : Type*} [Field K] [CharZero K] (y t : K) :
    (selectedDefectNumerator y).eval t =
      (defectP3 y).eval t + qEval rawDefectCorrection y * vanishing 1 t := by
  rw [selectedDefectNumerator, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, opening_read]

private theorem guide_restore {K : Type*} [Field K] [CharZero K] (d t : K) :
    guide d (d*t) =
      5*d^2*(((18/5 : ℚ) : K) + t*(((-3 : ℚ) : K) + t*(((2/5 : ℚ) : K) + t*0))) := by
  norm_num [guide, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]; ring

private theorem delta_add_guide {K : Type*} [CommRing K] (d e g h : K) :
    30*d^3*(e*(g-h)) + (6*d*e)*(5*d^2*h) = 30*d^3*(e*g) := by ring

private theorem delta_equality {K : Type*} [CommRing K] (a b c : K) :
    -(a+b*c) = -a-b*c := by ring

private theorem eval_clearedN {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    clearedN y = 30*(D : K)^3*(qEval ell y * qEval (vecAt selectedDefect 3) y) := by
  have hdelta := (PrimitiveF.eval_deltaValue_factored root).trans
    (LegacyRead.eval_deltaNum_factored root).symm
  have hscale := LegacyRead.eval_legacy_ell_delta_scaled root
  have hd : qEval ConstructorInternal.deltaNumerator y =
      qEval ell y * (qEval (vecAt selectedDefect 3) y - qEval (read ConstructorInternal.h aSeed) y) := by
    rw [eval_delta_shape root, mul_sub, eval_ell_mul_opening_defect root]
    exact delta_equality _ _ _
  have hh : guide (D : K) (eval ad y) = 5*(D : K)^2*qEval (read ConstructorInternal.h aSeed) y := by
    rw [LegacyRead.legacy_a_scale y, ConstructorInternal.eval_read_horner root]
    simp only [ConstructorInternal.h, List.map_cons, List.map_nil, DirectedRatBox.horner, eval_rat_singleton]
    exact guide_restore _ _
  rw [clearedN, PrimitiveF.eval_ellValue y, hdelta, hscale.1, hscale.2, hh, hd]
  exact delta_add_guide _ _ _ _

-- Only this identity joins the two opening evaluations. All operands of
-- ring are symbolic; no selector leaf is unfolded by the tactic.
private theorem cubic_restore {K : Type*} [CommRing K]
    (d s e a x l g qa qt r : K) (ha : qa+r*a = g*l) :
    (324*d^4*(e*a))*(s*d^2*(90*qt)) +
      54*(18*(30*d^3*(e*g))*(s*l)-(6*d*e)*(s*d^2*(90*qa)))*(d^3*x) =
      29160*s*d^6*(e*a)*(qt+r*x) := by
  have hr : r*a = g*l-qa := (eq_sub_iff_add_eq).2 ((add_comm _ _).trans ha)
  calc
    _ = (29160*s*d^6)*((e*a)*qt + e*(g*l-qa)*x) := by ring
    _ = _ := by rw [← hr]; ring

/-- One cleared read at any clock, using the actual cubic of the constructor.
No nonzero node, weight, or defect is needed. -/
theorem eval_scaledCubicRead {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (t : K) :
    scaledCubicRead y ((D : K)*t) =
      29160*headScale K*(D : K)^6*(qEval ell y*vanishing 1 (qEval aSeed y))*
        (selectedDefectNumerator y).eval t := by
  let a := qEval aSeed y
  let r := qEval rawDefectCorrection y
  let g := qEval (vecAt selectedDefect 3) y
  have ha : (defectP3 y).eval a + r*vanishing 1 a = g*literalL y 3 := by
    have h := eval_defectNumerator_opening root (3 : Fin 4)
    change (selectedDefectNumerator y).eval a = g*literalL y 3 at h
    exact (cubic_read y a).symm.trans h
  have he := (PrimitiveF.eval_ellValue y).trans (LegacyRead.eval_legacy_ell_delta_scaled root).1
  have hk : CondensedK.clearedK.read y = 324*(D : K)^4*(qEval ell y*vanishing 1 a) := by
    simpa only [vanishing, mul_one] using (CondensedK.eval_clearedK root)
  rw [scaledCubicRead, LegacyRead.legacy_a_scale y, eval_quadratic root t,
    eval_quadratic root a, hk, he, eval_clearedN root,
    eval_headL root 3, vanishing_restore, cubic_read]
  exact cubic_restore _ _ _ _ _ _ _ _ _ _ ha

/-- The same read at one of the ten literal physical clocks. -/
theorem eval_scaledCubicRead_atClock {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 10) :
    scaledCubicRead y (eval (atClock i.val) y) =
      29160*headScale K*(D : K)^6*(qEval ell y*vanishing 1 (qEval aSeed y))*
        (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) := by
  rw [LegacyRead.legacy_clock_scale root i]
  exact eval_scaledCubicRead root _

end RKResearch.Certified.SDIRK8ACWordWitness.CondensedCubic
