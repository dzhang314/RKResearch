module

public import RKReflectedNodal
public import RKDoubleMoment
public import AuditSDIRK8ActualNodalDefect
import Mathlib.Tactic.Ring

@[expose] public section

/-! Specialization to the actual ten-stage constructor, with no fresh
integer replay. Only the fit on the five squared nodes remains. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open ConstructorInternal (clocks vecAt factorHeads z)
open scoped BigOperators

noncomputable section
variable {K : Type*} [Field K]

def selectedDoubleDefectSquare (y : K) : Fin 5 → K :=
  ReflectedNodal.square (fun i => qEval (vecAt clocks i.val) y) (qEval z y)

def selectedDoubleDefectNumerator (y : K) (i : Fin 5) : K :=
  let p (j : Fin 10) := (selectedDefectNumerator y).eval (qEval (vecAt clocks j.val) y)
  p (ReflectedNodal.head i) * p (ReflectedNodal.head i).rev

def selectedDoubleDefectDenominator (y : K) (i : Fin 5) : K :=
  ReflectedNodal.centered (fun k => qEval (vecAt clocks k.val) y) (qEval z y) i *
    qEval (vecAt factorHeads.2 i.val) y

def selectedDoubleDefectValue (y : K) (i : Fin 5) : K :=
  selectedDoubleDefectNumerator y i / selectedDoubleDefectDenominator y i

def selectedEvenDoubleDefect (y : K) (e : ℕ) : K :=
  ∑ i : Fin 10, qEval (rawWeightOf tableau i) y * selectedCenteredClock y i^(2*e) *
    (qEval (vecAt selectedDefect i.rev.val) y*qEval (vecAt selectedDefect i.val) y)

variable [CharZero K] {y : K}

theorem eval_selected_double_defect_square_injective (root : eval P y = 0) :
    Function.Injective (selectedDoubleDefectSquare y) :=
  ReflectedNodal.square_injective _ _ (eval_selected_clock_injective root)
    (eval_selected_clock_reflected root)

theorem eval_selected_double_defect_den_ne_zero (root : eval P y = 0) (i : Fin 5) :
    selectedDoubleDefectDenominator y i ≠ 0 :=
  mul_ne_zero (ReflectedNodal.centered_ne_zero _ _ (eval_selected_clock_injective root)
    (eval_selected_clock_reflected root) i) (eval_headL_ne_zero root i)

/-- G0 and the doubled-clock G2 (four times the physical centered G2)
are the first two cases of this exact change of coordinates. -/
theorem eval_selected_even_double_defect_eq_nodal (root : eval P y = 0) (e : ℕ) :
    selectedEvenDoubleDefect y e =
      ∑ i : Fin 5, (-2*(4 : K)^4) *
        Lagrange.nodalWeight Finset.univ (selectedDoubleDefectSquare y) i *
        ((selectedDoubleDefectSquare y i)^e * selectedDoubleDefectValue y i) := by
  let x (i : Fin 10) := qEval (vecAt clocks i.val) y
  let b (i : Fin 10) := qEval (rawWeightOf tableau i) y
  let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
  let p (i : Fin 10) := (selectedDefectNumerator y).eval (x i)
  let l (i : Fin 5) := qEval (vecAt factorHeads.2 i.val) y
  let W := Lagrange.nodalWeight Finset.univ x
  have hd : ∀ i, b i * g i = p i * W i := eval_selected_nodal_defect_read root
  have hr (i : Fin 10) : b i.rev = b i :=
    congrArg (fun q => qEval q y) (raw_selected_weight_reflected i)
  have ht (i : Fin 5) : g (ReflectedNodal.head i).rev = -p (ReflectedNodal.head i).rev / l i := by
    let j : Fin 10 := (ReflectedNodal.head i).rev
    change g j = -p j / l i
    let L (a : Fin 10) := normalizedClockMoment (qEval z y)
      (Lagrange.nodal (Finset.univ.erase a) x) +
      (affineWeightPatch (qEval z y) (qEval lambdaSeed y)).eval (x a)
    have hb : b j = L j * W j := eval_selected_nodal_weight_read root j
    have hl : -l i = L j := (eval_legacy_L_nodal_pair root i).2
    rw [← hl] at hb
    have h := hd j
    rw [hb] at h
    have hw : W j ≠ 0 := Lagrange.nodalWeight_ne_zero
      (eval_selected_clock_injective root).injOn (Finset.mem_univ j)
    have hg : g j * (-l i) = p j := mul_right_cancel₀ hw (by
      calc _ = (-l i * W j) * g j := by ring
           _ = _ := h)
    simpa only [div_neg_eq_neg_div'] using
      (eq_div_iff (neg_ne_zero.mpr (eval_headL_ne_zero root i))).mpr hg
  exact ReflectedNodal.even_self_pair_eq_nodal x b g p (qEval z y) l
    (eval_selected_clock_reflected root) hr (fun i => hd (ReflectedNodal.head i)) ht e

/-- A single degree-two fit suffices for the two actual double-defect
moments. The fit itself is an explicit hypothesis, not a readout. -/
theorem eval_selected_double_defects_of_quadratic_fit (root : eval P y = 0)
    (q : Polynomial K) (hq : q.natDegree ≤ 2)
    (hfit : ∀ i, selectedDoubleDefectValue y i = q.eval (selectedDoubleDefectSquare y i)) :
    selectedEvenDoubleDefect y 0 = 0 ∧ selectedEvenDoubleDefect y 1 = 0 := by
  have h := two_even_moments_of_quadratic_fit (selectedDoubleDefectSquare y)
    (selectedDoubleDefectValue y) (eval_selected_double_defect_square_injective root)
    (-2*(4 : K)^4) q hq hfit
  refine ⟨(eval_selected_even_double_defect_eq_nodal root 0).trans ?_,
    (eval_selected_even_double_defect_eq_nodal root 1).trans ?_⟩
  · simpa only [pow_zero, one_mul] using h.1
  · simpa only [pow_one] using h.2

/-- The fit may be paid in cleared form and with any nonzero common
multiplier. Both stage factors in the denominator are already paid. -/
theorem eval_selected_double_defects_of_cleared_quadratic_fit (root : eval P y = 0)
    (scale : K) (hscale : scale ≠ 0) (q : Polynomial K) (hq : q.natDegree ≤ 2)
    (hfit : ∀ i, scale * selectedDoubleDefectNumerator y i =
      selectedDoubleDefectDenominator y i * q.eval (selectedDoubleDefectSquare y i)) :
    selectedEvenDoubleDefect y 0 = 0 ∧ selectedEvenDoubleDefect y 1 = 0 := by
  refine eval_selected_double_defects_of_quadratic_fit root (Polynomial.C scale⁻¹*q)
    (Polynomial.natDegree_mul_le.trans ?_) (fun i => ?_)
  · simpa only [Polynomial.natDegree_C, zero_add] using hq
  · rw [selectedDoubleDefectValue, Polynomial.eval_mul, Polynomial.eval_C]
    apply (div_eq_iff (eval_selected_double_defect_den_ne_zero root i)).mpr
    calc
      _ = scale⁻¹ * (scale * selectedDoubleDefectNumerator y i) := by
        rw [← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
      _ = _ := by rw [hfit i]; ring

#print axioms eval_selected_double_defect_square_injective
#print axioms eval_selected_even_double_defect_eq_nodal
#print axioms eval_selected_double_defects_of_quadratic_fit
#print axioms eval_selected_double_defects_of_cleared_quadratic_fit
end
end RKResearch.Certified.SDIRK8ACWordWitness
