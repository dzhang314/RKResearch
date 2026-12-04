module

public import RKCert.ReviewedNative.SDIRK8ValuationLegendreUniversal
public import RKCert.ReviewedNative.SDIRK8OriginalValuationClockPolynomial

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open RegularClock.KroneckerSource Tensor GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The second primitive valuation polynomial, on its actual original field and
with the equal-ratio and zero-stage-defect charts excluded explicitly. -/
theorem original_valuation_legendre (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (different : F.t/g≠F.u/g) :
    tensorValue g (F.t/g+F.u/g) ((F.t/g)*(F.u/g)) coefficients=0 := by
  obtain ⟨h,hu,hv⟩:=original_raw F o lo ng hd dirty
  exact primitive_of_identity ng different hu hv h (Packed.full_identity g _ _)

/-- Both literal symmetric tensors used in the historical valuation calculation,
at the same physical ratios. The first tensor alone requires neither of the two
additional hypotheses for the second tensor. -/
theorem two_primitive_inputs (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) (F : Frame A b g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (different : F.t/g≠F.u/g) :
    tensorValue g (F.t/g+F.u/g) ((F.t/g)*(F.u/g)) RegularClock.SymmetricSource.coefficients=0 ∧
      tensorValue g (F.t/g+F.u/g) ((F.t/g)*(F.u/g)) coefficients=0 :=
  ⟨RegularClock.original_valuation_clock o w lo ng hd walk F,
    original_valuation_legendre F o lo ng hd dirty different⟩

end RKResearch.Certified.Graded.DepthNine.Legendre
