module
public import ERK12WidthEighteenMinimumNormalizedLateUnit
public import ERK12WidthEighteenMinimumPrefixMaskPayment
public import ERK12NativeCardinalDegree
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- A true unseen fixed-model cardinal is an actual clearable
quintic input through the same physical cut. It gives the
full genuine primitive trace one original stage further. -/
theorem minimum_qzero_unseen_cardinal_trace
    (strict : ∀ i k,i ≤ k → A i k=0)
    {inputStop outputStop : Fin 18} (inp : inputStop.val ≤ 12)
    (step : outputStop.val ≤ inputStop.val+1)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A 2 U w)
    (bank : MinimumThreeMaskBank A U)
    {T g : Fin 18→K} (late : LateAt 12 T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:K[X]))
    (a : K) (fixed : originalLobattoClockD a=0)
    (unseen : ∀ i : Fin 18,i < inputStop→¬live U i→nodes A i≠a) :
    ∃ v∈U,∃ P : K[X],P.degree<(3:WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop →
        (primitive (cardinalInput a)).eval (nodes A i)=v i+P.eval (nodes A i)*w i := by
  let f := cardinalInput a
  let c := nodes A
  let u := weightedEval c bank.indicator f
  have paid : u∈U := by
    have e : u=(fun i=>f.eval (c i)*bank.indicator i) := by
      funext i
      exact weightedEval_apply c bank.indicator f i
    rw [e]
    exact clock_function_mem (fun v vU=>Head.stable (Submodule.mem_map_of_mem vU))
      (fun x=>f.eval x) bank.indicatorMem
  apply actual_minimum_mixed_prefix_mask_payment strict step Head f 0 (cardinal_input_degree a) (by rw [degree_zero]; exact WithBot.bot_lt_coe _)
  intro x
  refine ⟨u,paid,fun i pre _=>?_⟩
  have p : i < inputStop := pre
  change weightedEval c bank.indicator f i=(evalNodes A f+weightedEval c w 0) i
  rw [map_zero,add_zero,evalNodes_apply,weightedEval_apply,bank.indicatorExact]
  by_cases here : live U i
  · rw [ite_eq_left here,mul_one]
  · rw [ite_eq_right here,mul_zero]
    rcases minimum_late_qzero_actual_exterior_prefix late gU rel (pre.trans_le inp) here with z|model
    · rw [z]
      exact (cardinal_input_anchored a).symm
    · exact (cardinal_input_other_zero a (c i) (unseen i p here) fixed model).symm

/-- While a genuine fixed-grid scalar cardinal is unseen, two
independent reads at any already-open fixed clock are forbidden.
This uses the real physical clock, not a virtual completion. -/
theorem minimum_qzero_unseen_cardinal_forbids_complete
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} {a x : K}
    {cut : Fin 18}
    (trace : ∃ v∈U,∃ P : K[X],P.degree<(3:WithBot ℕ) ∧
      ∀ i : Fin 18,i < cut →
        (primitive (cardinalInput a)).eval (nodes A i)=v i+P.eval (nodes A i)*w i)
    (aroot : originalLobattoClockD a=0) (xroot : originalLobattoClockD x=0)
    {i j : Fin 18} (ic : i < cut) (jc : j < cut)
    (ie : ¬live U i) (je : ¬live U j)
    (xi : nodes A i=x) (xj : nodes A j=x) (indep : w i≠w j) : False := by
  obtain ⟨v,vU,P,_,actual⟩ := trace
  have eqI := actual i ic
  have eqJ := actual j jc
  rw [val_eq_zero_of_not_live ie vU,zero_add,xi] at eqI
  rw [val_eq_zero_of_not_live je vU,zero_add,xj] at eqJ
  have product : P.eval x*(w i-w j)=0 := by rw [mul_sub,←eqI,←eqJ,sub_self]
  have p0 := (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr indep)
  apply cardinal_input_primitive_nonzero a x aroot xroot
  rwa [p0,zero_mul] at eqI

#print axioms minimum_qzero_unseen_cardinal_trace
#print axioms minimum_qzero_unseen_cardinal_forbids_complete

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
