module
public import ERK12WidthEighteenGaussFirstClockRatios
public import ERK12WidthEighteenAxisFreeRawOrigin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- If a pair of actual living abscissae has one of the specified
ratios, the original numerical raw sextic has no extra origin
dimension. This module checks the real arithmetic and transfers it
to the actual rank equality; paying the ratio itself is separate. -/
theorem actual_entire_raw_origin_free_of_first_clock_ratio
    (strict : ∀ l m,l≤m → A l m=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b)
    {i j : Fin 18} (bi : b i≠0) (bj : b j≠0)
    (ratio :
      let r := nodes A j/nodes A i
      r=1/2 ∨ r=3/7 ∨ r=4/7 ∨ 14*r^2-14*r+3=0) :
    (ghostSpace b⊓treeSpace A 6 : Submodule ℝ (Fin 18→ℝ))=zeroSpace A 6⊓ghostSpace b := by
  classical
  by_cases hx : (minimumLegendreSix ℝ).eval (nodes A i)=0
  · by_cases hy : (minimumLegendreSix ℝ).eval (nodes A j)=0
    · obtain ⟨h1,h2,h3,h4⟩ := real_gauss_first_clock_ratios_excluded hx hy
      dsimp only at ratio
      rcases ratio with r|r|r|r
      · exact (h1 r).elim
      · exact (h2 r).elim
      · exact (h3 r).elim
      · exact (h4 r).elim
    · exact actual_entirely_raw_six_origin_free_at_living_nonroot strict ho raw bj hy
  · exact actual_entirely_raw_six_origin_free_at_living_nonroot strict ho raw bi hx

#print axioms actual_entire_raw_origin_free_of_first_clock_ratio

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
