module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationAllSections

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open RKResearch GradedPathHeight RegularClock.FrontClock

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- In an all-dirty, width-ten actual frame on the repeated equal-opening
component, each fourth clock avoids its own first three occupied clocks.
The proof neither cancels the clock determinant's leading coefficient
nor assumes that the two fourth clocks are distinct. -/
theorem actual_fourths_unoccupied (T : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0)
    (same : T.u/g=T.t/g) (D0 : Split337.carrier g (T.t/g)=0) :
    (∀j : Fin 3, nodes A (T.spine.node 3)≠
        nodes A (RKResearch.Certified.Graded.DepthNine.Legendre.site T.spine.node j)) ∧
    (∀j : Fin 3, nodes A (T.spine.node 6)≠
        nodes A (RKResearch.Certified.Graded.DepthNine.Legendre.site T.rearSites j)) := by
  constructor
  · intro j h
    obtain ⟨pole,row⟩:=original_front_occupation T o lo ng hd dirty j h
    rw [same] at row
    exact (shared_raw_unoccupied false j g (T.t/g) pole D0) row
  · intro j h
    obtain ⟨pole,row⟩:=original_reverse_occupation T o lo ng hd dirty j h
    rw [same] at pole row
    exact (shared_raw_unoccupied true j g (T.t/g) pole D0) row

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
