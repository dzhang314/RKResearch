module

public import RKCert.ReviewedNative.SDIRK8NegativeWholePayment
public import RKCert.ReviewedNative.SDIRK8RepeatedCarrierFromWholePayment

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open RKResearch RegularClock.FrontClock.Split337

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The repeated (degree-seven by degree-six) equal-opening carrier
cannot occur in an actual all-dirty, nine-edge strict SDIRK tableau
of order at least eight. No fourth-stage separation, occupancy, or
rank condition is imposed. The other equal-opening component and
unequal opening charts are outside this theorem. -/
theorem actual_repeated_carrier_excluded
    (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0)
    (shared : F.u/g=F.t/g) (D0 : carrier g (F.t/g)=0) : False :=
  actual_repeated_carrier_excluded_with_whole_payment checked_whole_negative_payment
    F o lo ng hd dirty shared D0

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
