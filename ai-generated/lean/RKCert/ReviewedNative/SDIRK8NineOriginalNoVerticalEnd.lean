module

public import RKCert.ReviewedNative.SDIRK8GuardedOnePhysicalSquareUnit
public import RKCert.ReviewedNative.SDIRK8GuardedTwoPhysicalSquareUnit

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- On a genuine nine-edge dependency path, neither end opening of a width-at-most-ten
order-eight method can equal the diagonal or twice the diagonal. This is a statement
about the original tableau over a characteristic-zero field, not a count of reduced roots. -/
theorem no_vertical_end_on_nine_edges (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∀F : Frame A b g,F.t≠g ∧ F.u≠g ∧ F.t≠2*g ∧ F.u≠2*g:=by
  intro F
  obtain ⟨a,b₀⟩:=FibreOne.GuardedInverse.exclude_original o w lo ng hd walk F
  obtain ⟨c,d⟩:=FibreTwo.GuardedInverse.exclude_original o w lo ng hd walk F
  exact ⟨a,b₀,c,d⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
