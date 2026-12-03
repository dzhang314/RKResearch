module

public import RKCert.ReviewedNative.SDIRK8DelayedPhaseRead
public import RKCert.ReviewedNative.SDIRK8DelayedThirteenDiagonals

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open SmallProjectiveCubicCut SmallProjectiveCubicCut.Combinations IntegerPolyRootReplay Bank Bilateral
open GradedPathHeight ShiftedWords RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}

theorem frame_incident {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K} (F : Frame A b g)
    (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    Incident g (nodes A F.two) (nodes A F.five) := by
  refine ⟨(row_covariance _ _ _).trans (tensor_rows _ _ _ (F.mean_cuts o w low nz hd)).1,?_,?_⟩
  · exact (row_identity _ _ _).trans (two_original_delays o g F.D F.at2 F.at3 F.at4 F.at5 false)
  · exact (row_clock _ _ _).trans (two_original_delays o g F.D F.at2 F.at3 F.at4 F.at5 true)

/-- The original abscissae at the four middle levels have at most two
phase choices at the seventh factor, and exactly one possible tuple at
the twenty-eighth factor. No existence is concluded in either case. -/
theorem physical_middle_phase {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular) (g : K) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    ∃ F : Frame A b g,
      (eval d7 g=0 ∧ Seven g (nodes A F.two) (nodes A F.five)) ∨
      (eval d28 g=0 ∧ TwentyEight g (nodes A F.two) (nodes A F.five)) := by
  obtain ⟨F⟩:=physical_frame o w low g nz hd short
  have inc:=frame_incident F o w low nz hd
  refine ⟨F,?_⟩
  rcases two_factors_at_fixed_sites o g nz (FiveFortyTwo.cover_seven o w F.D).2 F.D
    F.at2 F.at3 F.at4 F.at5 (F.reflected o w low nz hd) with a|a
  · exact Or.inl ⟨a,at_seven inc a⟩
  · exact Or.inr ⟨a,at_twenty_eight inc a⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
