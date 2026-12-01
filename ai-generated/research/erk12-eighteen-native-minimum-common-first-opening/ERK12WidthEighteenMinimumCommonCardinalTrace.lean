module
public import ERK12WidthEighteenMinimumPrefixNumeratorFlags
public import ERK12WidthEighteenMinimumLiteralMaskPrefixPayment
public import ERK12NativeCardinalDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

private theorem minimum_cardinal_factor_numeric (a x : ℝ)
    (root : originalLobattoClockD a=0) :
    (x-a)*(cardinalInput a).eval x=(132:ℝ)^3*x*originalLobattoClockD x := by
  simp only [originalLobattoClockD] at root
  simp only [cardinalInput,eval_add,eval_monomial,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,
    originalLobattoClockD]
  linear_combination -((132:ℝ)^3*x)*root

/-- A quadratic nonzero numerator can be divided by a genuine common
root once. The head companion's bound retains the linear slot even
when that common root also remains in the companion. -/
theorem minimum_common_quadratic_head_companion {Q : ℝ[X]} (nonzero : Q≠0)
    (degree : Q.natDegree ≤ 2) {a : ℝ} (qRoot : Q.eval a=0) :
    ∃ p : ℝ[X],p.degree < (2:WithBot ℕ) ∧
      (X-C a)*p= -(C ((132:ℝ)^3)*Q) := by
  obtain ⟨s,rep⟩ := dvd_iff_isRoot.mpr (show IsRoot Q a from qRoot)
  have sn : s≠0 := by intro gone; exact nonzero (by rw [rep,gone,mul_zero])
  have sd : s.natDegree ≤ 1 := by
    rw [rep,natDegree_mul (X_sub_C_ne_zero a) sn,natDegree_X_sub_C] at degree
    omega
  let p := -(C ((132:ℝ)^3)*s)
  have pd : p.natDegree ≤ 1 := by
    change (-(C ((132:ℝ)^3)*s)).natDegree ≤ 1
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans sd
  refine ⟨p,(degree_le_of_natDegree_le pd).trans_lt (by decide),?_⟩
  change (X-C a)*(-(C ((132:ℝ)^3)*s))= -(C ((132:ℝ)^3)*Q)
  rw [rep]
  ring

/-- The common cardinal and its literal bounded head clear the
actual exterior at every other physical clock, independent of
which other roots are shared and which rows are zero-weight. -/
theorem minimum_common_cardinal_clear_from_raw_relation
    {a x w : ℝ} {Q p : ℝ[X]}
    (aroot : originalLobattoClockD a=0) (apart : x≠a)
    (clear : x*originalLobattoClockD x=Q.eval x*w)
    (comp : (X-C a)*p= -(C ((132:ℝ)^3)*Q)) :
    (cardinalInput a).eval x+p.eval x*w=0 := by
  have probe := congrArg (fun p : ℝ[X]=>p.eval x) comp
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_neg] at probe
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr apart)
  calc
    (x-a)*((cardinalInput a).eval x+p.eval x*w)=
      (x-a)*(cardinalInput a).eval x+((x-a)*p.eval x)*w := by ring
    _=(132:ℝ)^3*(x*originalLobattoClockD x)+(-(132:ℝ)^3*Q.eval x)*w := by
      rw [minimum_cardinal_factor_numeric a x aroot,probe]
      ring
    _=0 := by rw [clear]; ring

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The only input condition that remains is the genuine own-clock
read on the original strict prefix. All older stage clocks are
left in place, including any numerical-zero exterior stage. -/
theorem actual_minimum_common_cardinal_prefix_trace
    (strict : ∀ i j,i≤j→A i j=0)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q p : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    {a : ℝ} (aroot : originalLobattoClockD a=0) (pd : p.degree < (2:WithBot ℕ))
    (comp : (X-C a)*p= -(C ((132:ℝ)^3)*Q))
    {inputStop outputStop : Fin 18} (room : inputStop.val ≤ 12)
    (step : outputStop.val ≤ inputStop.val+1)
    (own : ∀ i : Fin 18,i < inputStop → ¬live U i → nodes A i=a →
       (cardinalInput a).eval a+p.eval a*w i=0) :
    ∃ P : ℝ[X],P.degree < (3:WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop → ¬live U i →
        (primitive (cardinalInput a)).eval (nodes A i)=P.eval (nodes A i)*w i := by
  apply actual_minimum_literal_exterior_primitive_payment strict prot Head M room step
    (cardinalInput a) p (cardinal_input_degree a) pd
  intro i ii outside
  by_cases tie : nodes A i=a
  · rw [tie]
    exact own i ii outside tie
  · exact minimum_common_cardinal_clear_from_raw_relation aroot tie
      (minimum_actual_prefix_numerator_relation marker.originalLate gU rel ((show i.val < inputStop.val from ii).trans_le room) outside) comp

#print axioms minimum_common_quadratic_head_companion
#print axioms actual_minimum_common_cardinal_prefix_trace

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
