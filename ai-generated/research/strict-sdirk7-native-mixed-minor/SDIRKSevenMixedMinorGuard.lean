module
public import SDIRKSevenMixedProjection
public import SDIRKSevenMixedMinorTransfer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact nonzero fiber minor for the actual degree-30 mixed chart -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.CoefficientResultant RKResearch.SDIRKSeven.MixedMinorReceipt
open scoped Matrix BigOperators

noncomputable section


section Integral

variable {R : Type*} [CommRing R]

set_option maxRecDepth 8192 in
theorem eval_mixedFiberDenCoeffs (z : R) :
    evalCoeffs (fun i => (mixedFiberDenCoeffs i:R)) z=mixedFiberDen z := by
  norm_num [evalCoeffs,Fin.sum_univ_succ,Fin.sum_univ_zero,mixedFiberDenCoeffs,denList,
    mixedFiberDen,cubicFiberMinor,cubicBezout,coeffWedge,mixedProjectionQ,mixedProjectionG]
  ring

set_option maxRecDepth 8192 in
theorem eval_mixedSpectralCoeffs (z : R) :
    evalCoeffs (fun i => (mixedSpectralCoeffs i:R)) z=mixedFactor30 z := by
  norm_num [evalCoeffs,Fin.sum_univ_succ,Fin.sum_univ_zero,mixedSpectralCoeffs,
    mixedFactor30,spectralList,mixedFactor30Coeffs,List.foldr]
  ring

end Integral

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 6000000 in
/-- No exact root of the actual degree-30 factor can make the fiber minor
zero. This proof specializes only the integer coefficient data, never
the candidate's horizon. -/
theorem mixedFiberDen_ne_zero_of_factor30 {z : K} (hf : mixedFactor30 z=0) :
    mixedFiberDen z≠0 := by
  intro hD
  apply no_common_mixed_list_roots z
  change evalCoeffs (fun i => (mixedSpectralCoeffs i:K)) z=0 ∧
    evalCoeffs (fun i => (mixedFiberDenCoeffs i:K)) z=0
  rw [eval_mixedSpectralCoeffs,eval_mixedFiberDenCoeffs]
  exact ⟨hf,hD⟩

/-- No additional fiber-minor premise is needed for a true guarded mixed
projection. The former fraction-free read now has a proven denominator. -/
theorem MixedProjectionRead.spacing_exact {z s : K} (h : MixedProjectionRead z s) :
    s=mixedFiberNum z/mixedFiberDen z :=
  h.spacing_of_minor (mixedFiberDen_ne_zero_of_factor30 h.spectral)

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

theorem actual_ZA_spacing_exact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : A 2 1=0) (b5 : b 5≠0) (hr : rearNearTap γ A b≠0)
    (h1 : rearFirstGap γ A≠1) (h2 : rearFirstGap γ A≠2) :
    rearFirstGap γ A=mixedFiberNum γ⁻¹/mixedFiberDen γ⁻¹ :=
  (actual_ZA_degree30_projection ho ha hd hγ hf b5 hr h1 h2).spacing_exact

theorem actual_AZ_spacing_exact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (h1 : frontFirstGap γ A≠1) (h2 : frontFirstGap γ A≠2) :
    frontFirstGap γ A=mixedFiberNum γ⁻¹/mixedFiberDen γ⁻¹ :=
  (actual_AZ_degree30_projection ho ha hd hγ hf hr h1 h2).spacing_exact

#print axioms mixedFiberDen_ne_zero_of_factor30
#print axioms actual_ZA_spacing_exact
#print axioms actual_AZ_spacing_exact

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
