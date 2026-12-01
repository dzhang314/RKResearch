module
public import ERK12QZeroRealSquareDispatch

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair QZeroSquare
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The original real minimum three-living-unit chart cannot have
zero normalized numerator. Original HasOrder pays both different
physical zero chronologies, and all real determinant exits are
exactly checked. This does not exclude nonzero numerators or
unrelated minimum-rank charts. -/
theorem actual_real_minimum_qzero_false
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X])) : False := by
  obtain ⟨a,x,P,L,paid⟩ := actual_real_minimum_qzero_scalar_ingress strict ho f6 last D F prot
    Head inside w4 quiet M marker gU rel
  exact real_qzero_scalar_chart_false paid

/-- The already-paid late relation can now be selected with its
actual polynomial numerator nonzero. This is the exact handoff
to the coprime and common-root nonzero branches. -/
theorem actual_real_minimum_nonzero_late_numerator
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ u∈U,∀ k,quadraticSeed A b k*u k=0)
    (M : MinimumThreeUnitPlacedMasks A b t U) :
    ∃ T g : Fin 18→ℝ,∃ Q : ℝ[X],MinimumLateUnitMarker A b T ∧ g∈U ∧
      Q.natDegree≤2 ∧ Q≠0 ∧ MinimumLateUnitRelation A T g w Q := by
  obtain ⟨T,g,Q,marker,gU,degree,rel⟩ :=
    actual_real_minimum_three_unit_normalized_late_relation strict ho f6 last D F prot Head
      inside w4 quiet M
  refine ⟨T,g,Q,marker,gU,degree,fun q=>?_,rel⟩
  have z : MinimumLateUnitRelation A T g w (0:ℝ[X]) := q ▸ rel
  exact actual_real_minimum_qzero_false strict ho f6 last D F prot Head inside w4 quiet M marker gU z

#print axioms actual_real_minimum_nonzero_late_numerator
#print axioms actual_real_minimum_qzero_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
