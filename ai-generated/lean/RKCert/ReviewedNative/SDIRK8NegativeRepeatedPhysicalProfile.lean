module

public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedPhysicalTrace
public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedProjection

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open RKResearch RegularClock.FrontClock
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- A genuine negative-scale tableau on the repeated shared opening
satisfies both the degree-70 diagonal projection and the literal
homogeneous cubic trace equation. The eventual residue incompatibility
of these two conditions is a separate theorem. -/
theorem actual_negative_repeated_profile (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (D0 : Split337.carrier g (F.t/g)=0) (f : Fit F) (negative : f.lam=-1) :
    IntegerPolyRootReplay.eval negativeProjectionData g=0 ∧ negativeTrace g (F.t/g)=0 :=
  ⟨negative_projection_root g (F.t/g) ng D0
      (negative_even_and_p2 F o lo ng hd dirty shared f negative).1,
    negative_physical_trace_zero F o lo ng hd dirty shared f negative⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
