module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactLift
public import RKCert.ReviewedNative.SDIRK8RegularOpeningAxisTransport
public import RKCert.ReviewedNative.SDIRK8EqualOpeningOnlyRegularNegative

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open RKResearch ShiftedWords IntegerPolyRootReplay RegularClock.FrontClock.Split337

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Equal normalized openings are impossible on the all-dirty, genuine
nine-edge original chart. Neither a supplied fitted scale nor any
additional rank, clock-separation or occupant hypothesis is used. -/
theorem actual_equal_opening_excluded (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g) : False := by
  obtain ⟨_,even,disc,trace⟩ := actual_equal_opening_remaining_profile F o lo ng hd dirty shared
  have guards := actual_front_opening_guards F o lo ng hd dirty
  have root := regular_deflated_root (F.t/g) guards.u2
    (regular_raw_axis_root g (F.t/g) even disc)
  exact regular_negative_no_common_root g (F.t/g) root
    ((evenColumns_read g (F.t/g)).trans even) (reduced_trace_zero g (F.t/g) disc trace)

/-- In this original full-chain chart the two normalized openings must differ. -/
theorem actual_openings_distinct (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) : F.u/g≠F.t/g :=
  fun shared => actual_equal_opening_excluded F o lo ng hd dirty shared

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
