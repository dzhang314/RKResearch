module

public import RKCert.ReviewedNative.SDIRK8FourTwentyEightZeroPhysical
public import RKCert.ReviewedNative.SDIRK8FourQ28LInterpCase

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Phases Square QuadraticPackedRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- The complete four-file arithmetic argument, on the unselected original point. -/
theorem four_cases_paid (k : Case) (r : Bool) (g z : K) (p : Point k g z) : CasePaid k r g z := by
  cases k with
  | seven => cases r with
    | false => exact FourQ7LInterp.actual_case g z p
    | true => exact FourQ7ZInterp.actual_case g z p
  | twentyEight => cases r with
    | false => exact FourQ28LInterp.actual_case g z p
    | true => exact FourQ28ZInterp.actual_case g z p

/-- No extraction assumptions: without an active eight-edge path every
individual output weight annihilates its true quadratic defect. -/
theorem width_ten_no_eight_undetected (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : ∀ i,b i*D2 A i=0 :=
  undetected_of_four_files four_cases_paid o w lo g nz hd short

/-- This is not yet an eight-edge-path theorem: the remaining alternative
is the actual source-only defect, with its original silent output. -/
theorem width_ten_eight_or_source_only (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) :
    (∃ i,Steps (edgeMatrix A g) b 8 i) ∨
    ((∀ i,b i*D2 A i=0) ∧ ∃ (F : Frame A b g) (k : Case) (z : K), Point k g z ∧
      val (X k) g z=nodes A F.two ∧ val (Y k) g z=nodes A F.five ∧
      Scale A g 0 ∧ upperBeta F≠0 ∧ D2 A=g^2 • Pi.single F.z (1:K) ∧ b F.z=0) := by
  by_cases h : ∃ i,Steps (edgeMatrix A g) b 8 i
  · exact Or.inl h
  have short:=fun i p=>h ⟨i,p⟩
  have off:=width_ten_no_eight_undetected o w lo g nz hd short
  obtain ⟨F,k,z,B,p,x,y,S,_,_,away,_,_⟩:=physical_donor_specialization o w lo g nz hd short
  obtain ⟨zero,live,defect,silent⟩:=away off
  rw [zero] at S
  exact Or.inr ⟨off,F,k,z,p,x,y,S,live,defect,silent⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
