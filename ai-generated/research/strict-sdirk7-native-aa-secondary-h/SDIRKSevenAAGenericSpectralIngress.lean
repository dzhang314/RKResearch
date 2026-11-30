module

public import SDIRKSevenAASecondaryHActual
public import SDIRKSevenAAFourActual

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- Remaining spectral hypotheses after the four fixed sums. The
native state deliberately does not discard the possible cubic degree drop. -/
structure AAGenericSpectralRead (z u v : K) : Prop where
  primary : aaProjectionF (u+v) z=0
  noFixedSum : ¬aaSmallSum (u+v)
  second : aaQLeader z=0 ∨ aaProjectionH z (u+v)=0
  legendre : aaSecondaryD z (u+v) (u*v)=0

/-- Original ordinary order ingress. Every finite step is a literal
separate Boolean, and no compiler axiom occurs in this theorem. -/
theorem actual_guarded_AA_spectral_ingress_of_replays
    (primary : primaryCoeffPassed=true) (four : fourPassed=true)
    (dReceipt : secondaryCoeffPassed=true) (hReceipt : secondaryHPassed=true)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    AAGenericSpectralRead γ⁻¹ (frontFirstGap γ A) (rearFirstGap γ A) := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2
  exact ⟨actual_AA_primary_horizon_of_literal_coefficients primary point,
    actual_scalar_AA_four_sums_of_literal_replay four point,
    aa_actual_H_or_leader_zero_of_literal_receipts dReceipt hReceipt point,
    actual_AA_secondaryD_zero_of_literal_coefficients dReceipt point⟩

#print axioms actual_guarded_AA_spectral_ingress_of_replays

end RKResearch.Certified.MixedResidue.AAFour
end
