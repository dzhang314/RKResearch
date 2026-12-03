module

public import RKCert.ReviewedNative.SDIRK8ThirdFrontiersLive

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords GradedPathHeight Accelerated
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- The two indices need not agree. Both are original active stage
coordinates; on the right, the actual input is the literal b. -/
theorem original_live_coordinates (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀j,¬Steps (edgeMatrix A g) b 9 j)
    (D : Profile (edgeMatrix A g) b 8) (t : K) :
    (∃i,D.active i ∧ D.level i≤3 ∧ high A g t i≠0) ∧
      (∃j,D.active j ∧ 5≤D.level j ∧ low A b g t j≠0) := by
  obtain ⟨fh,rh⟩:=original_both_ends o w lo g ng hd no D t
  have all:=RearRead.cover_full o w lo ng hd D
  constructor
  · by_contra absent
    apply fh
    intro i ai hi
    by_contra gap
    exact absent ⟨i,ai,by omega,hi⟩
  · by_contra absent
    apply rh
    intro j hj
    refine ⟨all j,?_⟩
    by_contra gap
    exact absent ⟨j,all j,by omega,hj⟩

end RKResearch.Certified.Graded.DepthEight.LostHead
