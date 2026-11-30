module

public import SDIRKSevenAAFourQuotient
public import SDIRKSevenAAFourProgramFields

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The only arithmetic premise is the one finite Boolean. Each
specialized horizon identity is independently kernel-checked. -/
theorem actual_scalar_AA_four_sums_of_literal_replay (replay : fourPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) (hs : aaSmallSum (u+v)) : False := by
  obtain ⟨i,tag⟩ := aa_four_index_of_small hs
  have hroot := aa_four_horizon_zero_of_actual point i tag
  have units := actual_four_gate_units replay i z hroot
  change (@fourGates K (fieldOps K) (aaFourTag i) z).1≠0 ∧
    (@fourGates K (fieldOps K) (aaFourTag i) z).2≠0 at units
  letI : Arithmetic K := fieldOps K
  rw [fourGates_field,←tag] at units
  change aaWDen (u+v) z≠0 ∧
    aaRawQuadraticNorm z (-(aaWNum (u+v) z/aaWDen (u+v) z)) (u+v)≠0 at units
  have W : u*v=aaWNum (u+v) z/aaWDen (u+v) z := by
    apply (eq_div_iff units.1).mpr
    rw [mul_comm (u*v)]
    exact aa_w_product_numerator point
  have hz := aa_raw_norm_zero_of_contact point.D
  rw [W] at hz
  exact units.2 hz

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Actual strict order-seven exclusion at the four sums in the guarded
visible A/A chart. No abstract determinant identity, unit certificate,
or hypothesized ordinary order of a reverse method is an input. -/
theorem no_actual_AA_four_sums_of_literal_replay
    (replay : fourPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2)
    (hs : aaSmallSum (frontFirstGap γ A+rearFirstGap γ A)) : False := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2
  exact actual_scalar_AA_four_sums_of_literal_replay replay point hs

#print axioms actual_scalar_AA_four_sums_of_literal_replay
#print axioms no_actual_AA_four_sums_of_literal_replay

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
