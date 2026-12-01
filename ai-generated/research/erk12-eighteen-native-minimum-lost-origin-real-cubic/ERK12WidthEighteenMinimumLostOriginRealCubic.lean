module
public import ERK12WidthEighteenRealGaussOmittedPrimitive
public import ERK12WidthEighteenMinimumLostOriginActiveRead

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- In the original real growing-visible aligned minimum chart
with lost physical origin, the genuine low pure core contains all
cubic defects and the actual head length is at most three. -/
theorem actual_real_minimum_lost_origin_cubic_core
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (lost : b 0=0) {r : ℕ} {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ}
    (Head : MinimumLiveHead A r U w) :
    zeroSpace A 3≤U ∧ r≤3 :=
  actual_lost_origin_cubic_core_of_omitted_law strict ho f6 last D F lost
    real_legendre_six_omitted_primitive Head

#print axioms actual_real_minimum_lost_origin_cubic_core

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
