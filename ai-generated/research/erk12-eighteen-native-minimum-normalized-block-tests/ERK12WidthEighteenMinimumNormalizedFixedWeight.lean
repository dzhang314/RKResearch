module
public import ERK12WidthEighteenMinimumCommonNormalizedModel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- The fixed model multiplier at a genuinely opened common root,
or at an ordinary model root. Unbegun common axes are not assigned
this value by the matching condition. -/
def minimumCommonCalibratedWeight (P : MinimumCommonNormalizedModel M w Q) (a : ℝ) : ℝ :=
  if a∈P.shared then
    a/(P.q.eval a-a*(originalDeflatedD P.grid P.shared).eval a*P.z a)
  else a/P.q.eval a

abbrev minimumNormalizedNumerator (P : MinimumCommonNormalizedModel M w Q)
    (F p : ℝ[X]) : ℝ[X] :=
  commonNormalizedNumerator P.grid P.shared P.q F p

theorem minimum_common_calibrated_weight_nonzero (P : MinimumCommonNormalizedModel M w Q)
    {a : ℝ} (am : a∈P.grid) :
    minimumCommonCalibratedWeight P a≠0 := by
  have a0 : a≠0 := ne_of_gt (P.interior a am).1
  by_cases aj : a∈P.shared
  · rw [minimumCommonCalibratedWeight,ite_eq_left aj]
    exact div_ne_zero a0 (P.pivot a aj)
  · rw [minimumCommonCalibratedWeight,ite_eq_right aj]
    exact div_ne_zero a0 (P.qOutside a (Finset.mem_sdiff.mpr ⟨am,aj⟩))

/-- Noncommon fixed values of the normalized scalar read are automatic,
independently of whether the original prefix has observed that label. -/
theorem minimum_common_ordinary_fixed_read_eq (P : MinimumCommonNormalizedModel M w Q)
    {a : ℝ} (am : a∈P.grid) (apart : a∉P.shared) (F p : ℝ[X]) :
    ((X:ℝ[X])*F).eval a=minimumCommonCalibratedWeight P a*(minimumNormalizedNumerator P F p).eval a := by
  have atDiff := Finset.mem_sdiff.mpr ⟨am,apart⟩
  have da : (originalDeflatedD P.grid P.shared).eval a=0 := by
    by_contra nz
    exact ((original_deflated_D_eval_ne_iff P.grid P.shared a).mp nz) atDiff
  simp only [minimumCommonCalibratedWeight,ite_eq_right apart,minimumNormalizedNumerator,
    commonNormalizedNumerator,eval_mul,eval_add,eval_X,da,zero_mul,add_zero]
  rw [←mul_assoc,div_mul_cancel₀ _ (P.qOutside a atDiff)]

#print axioms minimum_common_calibrated_weight_nonzero
#print axioms minimum_common_ordinary_fixed_read_eq

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
