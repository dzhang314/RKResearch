module

public import RKCert.ReviewedNative.SDIRK8PositiveRepeatedMidpointExclusion
public import RKCert.ReviewedNative.SDIRK8PositiveRegularMidpointExclusion

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator

open RKResearch ShiftedWords LocalCubic RegularClock.FrontClock

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The original scale-one case cannot occur at equal normalized openings.
The repeated and nonrepeated carriers use different fourth-clock geometry. -/
theorem actual_positive_equal_opening_excluded (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (f : Fit F) (signOne : f.lam=1) : False := by
  by_cases D0 : Split337.carrier g (F.t/g)=0
  · exact actual_positive_repeated_excluded F o lo ng hd dirty shared D0 f signOne
  · exact actual_positive_regular_excluded F o lo ng hd dirty shared D0 f signOne

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
