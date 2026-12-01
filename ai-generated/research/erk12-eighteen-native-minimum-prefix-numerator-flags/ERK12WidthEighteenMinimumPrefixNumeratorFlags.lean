module
public import ERK12WidthEighteenMinimumPrefixExteriorReads
public import ERKNativeFirstTwoCompletions
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

section Field
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- On a genuine original exterior row the normalized suffix relation
is numerical before any cancellation. This includes possible zero
and common-clock poles. -/
theorem minimum_actual_prefix_numerator_relation
    {U : Submodule K (Fin 18→K)} {T g w : Fin 18→K}
    (late : LateAt 12 T) (gU : g∈U) {Q : K[X]} (rel : MinimumLateUnitRelation A T g w Q)
    {i : Fin 18} (early : i.val < 12) (outside : ¬live U i) :
    nodes A i*originalLobattoClockD (nodes A i)=Q.eval (nodes A i)*w i := by
  have e := congrFun rel i
  change unitSixModel A i=(T+g+weightedEval (nodes A) w Q) i at e
  rw [Pi.add_apply,Pi.add_apply,late i early,val_eq_zero_of_not_live outside gU,
    zero_add,zero_add,weightedEval_apply,unitSixModel_at] at e
  exact e

end Field

section Real
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Three literal read constraints preserved before cancelling
a common root of the fixed model and the unknown numerator. -/
structure MinimumPrefixNumeratorFlags
    (c w : Fin 18→ℝ) (R : Finset (Fin 18)) (Q : ℝ[X]) : Prop where
  scalar : ∀ i∈R,c i*originalLobattoClockD (c i)=Q.eval (c i)*w i
  atZero : ∀ i∈R,c i=0 → Q.eval 0=0
  repeated : ∀ i∈R,∀ j∈R,i≠j → c i=c j →
    c i≠0 ∧ originalLobattoClockD (c i)=0 ∧ Q.eval (c i)=0
  independent : ∀ i∈R,∀ j∈R,i≠j → c i=c j → w i≠w j

/-- In the actual minimum-rank chart, repeated physical clocks
are necessarily common roots of the two true polynomials.
The numeric-zero row, if present on the exterior, is different:
it pays the true denominator's origin root and can never complete. -/
theorem actual_minimum_prefix_numerator_flags
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q) :
    MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q := by
  let R := minimumEightPrefixRows M
  let c := nodes A
  have ext := (minimum_eight_prefix_rows_actual M).2
  obtain ⟨atZero,separate⟩ :=
    actual_minimum_prefix_exterior_reads strict ho f6 last D F prot Head w4 quiet M marker gU rel
  have app (i : Fin 18) (iR : i∈R) : c i*originalLobattoClockD (c i)=Q.eval (c i)*w i :=
    minimum_actual_prefix_numerator_relation marker.originalLate gU rel (ext i iR).1 (ext i iR).2.2
  refine ⟨app,?_,?_,fun i iR j jR ne same=>(separate i iR j jR ne same).2⟩
  · intro i iR zero
    have wn := atZero i iR zero
    have e := app i iR
    rw [show c i=0 from zero,zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_right wn
  · intro i iR j jR ne same
    obtain ⟨nonzero,indep⟩ := separate i iR j jR ne same
    have first := app i iR
    have second := app j jR
    rw [show c j=c i from same.symm] at second
    have prod : Q.eval (c i)*(w i-w j)=0 := by
      rw [mul_sub,←first,←second,sub_self]
    have q0 := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr indep)
    have d0 : originalLobattoClockD (c i)=0 := by
      rw [q0,zero_mul] at first
      exact (mul_eq_zero.mp first).resolve_left nonzero
    exact ⟨nonzero,d0,q0⟩

#print axioms minimum_actual_prefix_numerator_relation
#print axioms actual_minimum_prefix_numerator_flags
end Real

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
