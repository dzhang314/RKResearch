module
public import ERK12WidthEighteenMinimumRawCoreLateMarker
public import ERK12WidthEighteenTerminalModel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive LiveCore CardinalPair
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def MinimumLateUnitRelation (A : Matrix (Fin 18) (Fin 18) K)
    (T g w : Fin 18→K) (Q : K[X]) : Prop :=
  unitSixModel A=T+g+weightedEval (nodes A) w Q

/-- Normalize the actual late unit marker to the published
original X·D model, keeping its whole literal support. The
head numerator is the original F6 polynomial of degree <=2. -/
theorem minimum_normalized_late_marker_relation
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A 2 U w)
    {v : Fin 18→K} (actual : MinimumLateUnitMarker A b v) :
    ∃ T g : Fin 18→K, ∃ Q : K[X],MinimumLateUnitMarker A b T ∧ g∈U ∧
      Q.natDegree≤2 ∧ MinimumLateUnitRelation A T g w Q := by
  let s := (42*row b v)⁻¹
  let T := s•v
  have pay : T-unitSixModel A∈zeroSpace A 6 :=
    actual_unit_clock_marker_normalized strict ho actual.actualSix actual.onlyUnit actual.mass
  have six : unitSixModel A-T∈zeroSpace A 6 := by
    have e := (zeroSpace A 6).neg_mem pay
    rwa [neg_sub] at e
  rw [Head.six] at six
  obtain ⟨g,gU,Q,deg,rep⟩ := HeadFiber.exists_poly six
  have Qdeg : Q.natDegree≤2 := by
    by_cases zero : Q=0
    · simp [zero]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt zero).mpr deg)
  have sn : s≠0 := inv_ne_zero (mul_ne_zero (by norm_num) actual.mass)
  refine ⟨T,g,Q,⟨(treeSpace A 6).smul_mem _ actual.actualSix,actual.originalLate.smul s,?_,?_⟩,
    gU,Qdeg,?_⟩
  · intro i off
    change s*v i=0
    rw [actual.onlyUnit i off,mul_zero]
  · change row b (s•v)≠0
    rw [map_smul,smul_eq_mul]
    exact mul_ne_zero sn actual.mass
  · have r := (sub_eq_iff_eq_add.mp rep)
    change MinimumLateUnitRelation A T g w Q
    unfold MinimumLateUnitRelation
    rw [r]
    abel

/-- The zero numerator has no foreign nonzero exterior event
on the true prefix. This is a pointwise statement using the
actual late support and no quadrature or event-count argument. -/
theorem minimum_late_qzero_actual_exterior_prefix
    {U : Submodule K (Fin 18→K)} {T g w : Fin 18→K}
    (late : LateAt 12 T) (gU : g∈U) (rel : MinimumLateUnitRelation A T g w (0:K[X]))
    {i : Fin 18} (early : i.val < 12) (outside : ¬live U i) :
    nodes A i=0∨originalLobattoClockD (nodes A i)=0 := by
  have e := congrFun rel i
  change unitSixModel A i=(T+g+weightedEval (nodes A) w (0:K[X])) i at e
  rw [map_zero,Pi.add_apply,Pi.add_apply,Pi.zero_apply,late i early,
    val_eq_zero_of_not_live outside gU,add_zero,add_zero,unitSixModel_at] at e
  exact mul_eq_zero.mp e

end

section Real
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The original remaining real three-unit chart has a genuine
normalized delayed scalar relation. Both physical mask shapes
are consumed; in neither case is an original stage replaced. -/
theorem actual_real_minimum_three_unit_normalized_late_relation
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0) (M : MinimumThreeUnitPlacedMasks A b t U) :
    ∃ T g : Fin 18→ℝ, ∃ Q : ℝ[X],MinimumLateUnitMarker A b T ∧ g∈U ∧
      Q.natDegree≤2 ∧ MinimumLateUnitRelation A T g w Q := by
  obtain ⟨v,marker⟩ : ∃ v : Fin 18→ℝ,MinimumLateUnitMarker A b v := by
    by_cases paired : M.hasPair
    · exact actual_minimum_three_unit_pair_core_late_marker strict ho f6 last D F P Head inside w4 quiet M paired
    · exact actual_minimum_three_unit_raw_core_late_marker strict ho f6 last D F P Head w4 quiet M paired
  exact minimum_normalized_late_marker_relation strict ho Head marker

end Real

#print axioms minimum_normalized_late_marker_relation
#print axioms minimum_late_qzero_actual_exterior_prefix
#print axioms actual_real_minimum_three_unit_normalized_late_relation

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
