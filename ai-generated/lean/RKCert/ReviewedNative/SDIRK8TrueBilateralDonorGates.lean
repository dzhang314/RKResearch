module

public import RKCert.ReviewedNative.SDIRK8FiveJetWordTransfer
public import RKCert.ReviewedNative.GradedFiveJetHomogeneity
public import RKCert.ReviewedNative.SDIRK8BilateralCover

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Decorations ShiftedWords Bilateral CubicReads FrontRead RearRead TwoSiteSquare
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

theorem paid_front_gate (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {B : K} (law : Scale A g B) :
    gate (Fjet (scalar g) g (nodes A F.five)) g B (shift A g F.two) (shift A g F.three)=0 := by
  have bill:=scaled_four_front (paid o g) g (nodes A F.five)
  rw [scaled_gate bill,early_exact,ordinary_five_square F o w lo nz hd short law,mul_zero]

theorem paid_reverse_gate (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (detected : ¬∀ i,b i*D2 A i=0) :
    gate (Rjet (scalar g) g (nodes A F.two)) g (upperBeta F) (rearShift A g F.five) (rearShift A g F.four)=0 := by
  have bill:=scaled_four_rear (paid o g) g (nodes A F.two)
  rw [scaled_gate bill,late_exact,signed_five_square F o w lo nz hd detected,mul_zero]

/-- Two genuine donor-parameter equations for the original width-ten
method. The ordinary equation is unconditional in detection; the
opposite equation is guarded by the original coordinatewise test. -/
theorem physical_donor_gates (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    ∃ (F : Frame A b g) (B : K),Scale A g B ∧
      gate (Fjet (scalar g) g (nodes A F.five)) g B (shift A g F.two) (shift A g F.three)=0 ∧
      ((¬∀ i,b i*D2 A i=0) →
        gate (Rjet (scalar g) g (nodes A F.two)) g (upperBeta F) (rearShift A g F.five) (rearShift A g F.four)=0) := by
  obtain ⟨F⟩:=physical_frame o w lo g nz hd short
  obtain ⟨B,law⟩:=scale_exists o w lo nz hd
  exact ⟨F,B,law,paid_front_gate F o w lo nz hd short law,paid_reverse_gate F o w lo nz hd⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
