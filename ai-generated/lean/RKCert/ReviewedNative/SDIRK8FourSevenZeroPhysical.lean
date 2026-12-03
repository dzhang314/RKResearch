module

public import RKCert.ReviewedNative.SDIRK8FourQ7ZInterpCase

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Phases Square QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

/-- A paid scalar file forbids the matching true physical opening.
No nonzero-output or artificial normalization premise enters here. -/
theorem not_paid_frame (F : Frame A b g) (k : Case) (sil : Bool) (z : K) (file : CasePaid k sil g z)
    (x : val (X k) g z=nodes A F.two) (y : val (Y k) g z=nodes A F.five)
    (S : Scale A g (val (survivor k false) g z))
    (R : upperBeta F=(if sil then 0 else val (survivor k true) g z))
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : False := by
  obtain ⟨D,e⟩:=file
  exact physical_four_contradiction F o w lo nz hd short S D (by simpa only [x,y,←R] using e)

/-- First complete native scalar case: in the degree-seven clock phase
both possible middle-clock values have been retained. Detection on
this phase cannot coexist with a zero signed opening. -/
theorem seven_signed_live (F : Frame A b g) (z : K) (p : Point .seven g z)
    (x : val (X .seven) g z=nodes A F.two) (y : val (Y .seven) g z=nodes A F.five)
    (S : Scale A g (val (survivor .seven false) g z))
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : upperBeta F≠0 := by
  intro zero
  exact not_paid_frame F .seven true z (FourQ7ZInterp.actual_case g z p) x y S zero o w lo nz hd short

/-- Original detection selects either a live signed opening in the
degree-seven phase or the untouched degree-twenty-eight phase. -/
theorem seen_seven_live_or_twenty_eight (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) (seen : ¬∀ i,b i*D2 A i=0) :
    ∃ (F : Frame A b g) (k : Case) (z : K), Point k g z ∧
      val (X k) g z=nodes A F.two ∧ val (Y k) g z=nodes A F.five ∧
      Scale A g (val (survivor k false) g z) ∧
      (upperBeta F=0 ∨ upperBeta F=val (survivor k true) g z) ∧
      (k=Case.seven → upperBeta F=val (survivor k true) g z ∧ upperBeta F≠0) := by
  obtain ⟨F,k,z,B,p,x,y,S,_,_,_,opts,_⟩:=physical_donor_specialization o w lo g nz hd short
  obtain ⟨head,back⟩:=opts seen
  rw [head] at S
  refine ⟨F,k,z,p,x,y,S,back,?_⟩
  rintro rfl
  have live:=seven_signed_live F z p x y S o w lo nz hd short
  exact ⟨back.resolve_left live,live⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
