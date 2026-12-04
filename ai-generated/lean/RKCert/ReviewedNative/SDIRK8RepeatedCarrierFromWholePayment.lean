module

public import RKCert.ReviewedNative.SDIRK8NegativeWholeSemanticProjection
public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedPhysicalProfile
public import RKCert.ReviewedNative.SDIRK8PositiveRepeatedMidpointExclusion

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open RKResearch RegularClock.FrontClock.Split337

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The only remaining premise of this original-tableau dispatcher is
the one whole-residue inverse payment. Neither the actual fit nor
an exceptional stage/clock hypothesis is supplied by the caller. -/
theorem actual_repeated_carrier_excluded_with_whole_payment
    (payment : WholeNegativePayment)
    (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0)
    (shared : F.u/g=F.t/g) (D0 : carrier g (F.t/g)=0) : False := by
  obtain ⟨f⟩ := has_fit F o lo ng hd dirty
  obtain hp|hn := actual_repeated_scale_sign F o lo ng hd dirty shared D0 f
  · exact Accelerator.actual_positive_repeated_excluded F o lo ng hd dirty shared D0 f hp
  · obtain ⟨diag,trace⟩ := actual_negative_repeated_profile F o lo ng hd dirty shared D0 f hn
    exact negative_repeated_incompatible_via_whole payment g (F.t/g) diag D0 trace

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
