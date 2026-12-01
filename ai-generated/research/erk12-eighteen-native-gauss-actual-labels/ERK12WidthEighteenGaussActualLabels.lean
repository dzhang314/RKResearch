module
public import ERK12WidthEighteenGaussRealRootBoxes
public import ERK12WidthEighteenMinimumLostOriginGaussian

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}

/-- Bijection between numerically sorted Gauss boxes and the literal
living nonunit stage set, without assuming any chronology of those
six physical slots or any prior choice of their clocks. -/
theorem actual_real_lost_origin_gaussian_label_bijection
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) {t : Fin 18}
    (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (originRaw : b 0=0) :
    ∃ z : Fin 6→ℝ,StrictMono z ∧
      (∀ k,realGaussLo k<z k ∧ z k<realGaussHi k ∧ (minimumLegendreSix ℝ).eval (z k)=0) ∧
      (∀ i∈minimumLivingOffUnit A b,∃! k : Fin 6,z k=nodes A i) ∧
      (∀ k : Fin 6,∃! i : Fin 18,i∈minimumLivingOffUnit A b ∧ nodes A i=z k) := by
  classical
  obtain ⟨z,increasing,window,full⟩ := real_shifted_legendre_six_exact_boxes
  obtain ⟨_,labeled⟩ := actual_minimum_lost_origin_gaussian_grid strict ho f6 last D F originRaw
  have inj := (actual_minimum_delayed_visible_living_census strict ho f6 last D F).1
  refine ⟨z,increasing,window,?_,?_⟩
  · intro i hi
    have root : (minimumLegendreSix ℝ).eval (nodes A i)=0 :=
      (labeled _).mpr (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    obtain ⟨k,eq⟩ := (full _).mp root
    exact ⟨k,eq,fun l he=>increasing.injective (he.trans eq.symm)⟩
  · intro k
    have h := (labeled _).mp (window k).2.2
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    exact ⟨i,⟨hi,eq⟩,fun j hj=>inj hj.1 hi (hj.2.trans eq.symm)⟩

#print axioms actual_real_lost_origin_gaussian_label_bijection

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
