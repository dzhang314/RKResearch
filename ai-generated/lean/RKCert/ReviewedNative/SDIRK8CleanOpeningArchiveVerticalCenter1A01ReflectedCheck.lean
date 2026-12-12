module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ReflectedFit

@[expose] public section

/-! The numerical equality of the exact six coordinates. The literal
scale, original A01 term, clean relation, and characteristic-zero
root must all pass the preceding kernel receipt. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open VerticalCenter1Model (centerOneCubic)

theorem a01_exact_candidate_check : a01CandidateFit := by
  unfold a01CandidateFit
  decide

theorem actual_A01_exact_candidate {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (a u : R) (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (live : a≠0) :
    (1470:R)^42*centerOneUnscaledA01 a u=
      a01SixRead ((1470:R)*a) u candidateA01Exact :=
  actual_A01_exact_candidate_of_fit a u clean cubic live a01_exact_candidate_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
