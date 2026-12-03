module

public import RKCert.ReviewedNative.SDIRK8FourSevenDetected
public import RKCert.ReviewedNative.SDIRK8FourQ28ZInterpCase

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Phases Square QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

theorem twenty_eight_signed_live (F : Frame A b g) (z : K) (p : Point .twentyEight g z)
    (x : val (X .twentyEight) g z=nodes A F.two) (y : val (Y .twentyEight) g z=nodes A F.five)
    (S : Scale A g (val (survivor .twentyEight false) g z))
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : upperBeta F≠0 := by
  intro zero
  exact not_paid_frame F .twentyEight true z (FourQ28ZInterp.actual_case g z p) x y S zero o w lo nz hd short

/-- The preceding degree-seven exclusion and the independently verified
degree-28 zero-signed file leave just one detected pair of openings. -/
theorem seen_forces_live_twenty_eight (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) (seen : ¬∀ i,b i*D2 A i=0) :
    ∃ (F : Frame A b g) (z : K), Point .twentyEight g z ∧
      val (X .twentyEight) g z=nodes A F.two ∧ val (Y .twentyEight) g z=nodes A F.five ∧
      Scale A g (val (survivor .twentyEight false) g z) ∧
      upperBeta F=val (survivor .twentyEight true) g z ∧ upperBeta F≠0 := by
  obtain ⟨F,z,p,x,y,S,R⟩:=seen_forces_twenty_eight o w lo g nz hd short seen
  have h:=twenty_eight_signed_live F z p x y S o w lo nz hd short
  exact ⟨F,z,p,x,y,S,R.resolve_left h,h⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
