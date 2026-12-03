module

public import RKCert.ReviewedNative.SDIRK8FourSevenZeroPhysical
public import RKCert.ReviewedNative.SDIRK8FourQ7LInterpCase

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Phases Square QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

/-- In a degree-seven physical frame the two actual signed alternatives
are individually contradictory, without selecting the quadratic middle clock. -/
theorem seven_calibrated_false (F : Frame A b g) (z : K) (p : Point .seven g z)
    (x : val (X .seven) g z=nodes A F.two) (y : val (Y .seven) g z=nodes A F.five)
    (S : Scale A g (val (survivor .seven false) g z))
    (R : upperBeta F=0 ∨ upperBeta F=val (survivor .seven true) g z)
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : False := by
  rcases R with zero|live
  · exact not_paid_frame F .seven true z (FourQ7ZInterp.actual_case g z p) x y S zero o w lo nz hd short
  · exact not_paid_frame F .seven false z (FourQ7LInterp.actual_case g z p) x y S live o w lo nz hd short

/-- A genuinely detected width-ten tableau without an active eight-edge
path now supplies the original degree-twenty-eight frame and calibrations. -/
theorem seen_forces_twenty_eight (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) (seen : ¬∀ i,b i*D2 A i=0) :
    ∃ (F : Frame A b g) (z : K), Point .twentyEight g z ∧
      val (X .twentyEight) g z=nodes A F.two ∧ val (Y .twentyEight) g z=nodes A F.five ∧
      Scale A g (val (survivor .twentyEight false) g z) ∧
      (upperBeta F=0 ∨ upperBeta F=val (survivor .twentyEight true) g z) := by
  obtain ⟨F,k,z,p,x,y,S,R,_⟩:=seen_seven_live_or_twenty_eight o w lo g nz hd short seen
  cases k with
  | seven => exact (seven_calibrated_false F z p x y S R o w lo nz hd short).elim
  | twentyEight => exact ⟨F,z,p,x,y,S,R⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
