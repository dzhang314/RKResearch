module
public import ERK12WeightXCubicScalarGate
public import ERK12WeightXJacobiMonic

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Polynomial RKCert.OneEscape WeightXCubic

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The fully native arithmetic gate for the actual weight-X
degree-six omitted-clock problem. The result is independent
of real ordering and of how the roots are physically placed. -/
theorem minimum_weight_x_cubic_omitted_law : MinimumWeightXCubicOmittedLaw K := by
  intro Q mon degree paid T x size roots atX xNe xOff both
  obtain ⟨τ,eq⟩ := weight_x_monic_six_pencil mon degree paid
  have root : (1716:K)⁻¹*j6 x+τ*j5 x=0 := (eq x).symm.trans atX
  have chosen (a : K) (ha : a∈T) : (1716:K)⁻¹*j6 a+τ*j5 a=0 :=
    (eq a).symm.trans (roots a ha)
  exact weight_x_cubic_omitted_pencil_false T size xNe xOff root chosen both.1 both.2

#print axioms minimum_weight_x_cubic_omitted_law

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
