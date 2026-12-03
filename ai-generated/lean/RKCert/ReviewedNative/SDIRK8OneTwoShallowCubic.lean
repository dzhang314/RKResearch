module

public import RKCert.ReviewedNative.SDIRK8FiveSuffixUndetected
public import RKCert.ReviewedNative.SDIRK8FortyTwoNonGaussian
public import RKCert.ReviewedNative.SDIRK8BlindSecondCubic

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords GradedPathHeight GradedPathHeight.Profile CubicReads RearRead FrontRead MidpointFour
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- Literal {1,2} chart: at nonzero scale the source and both
height-one donors are output-silent, and every actual height-two
shift is a root of the displayed sharp cubic. -/
theorem first_two_cubic (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (pair : (forwardProfile short).PairAt 1 u v) (dif : nodes A u≠nodes A v)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    ∃ B : K,Scale A g B ∧ (B≠0 → ∀ k,(forwardProfile short).active k →
      (forwardProfile short).level k=2 → b z=0 ∧ b u=0 ∧ b v=0 ∧ D2 A k=0 ∧
      let x:=shift A g k
      x^3-6*g*x^2+3*g^2*x+4*g^3=0) := by
  let D:=forwardProfile short
  obtain ⟨B,law⟩:=scale_exists o width low nz hd
  refine ⟨B,law,?_⟩
  intro non k act level
  have off:=five_terminal_undetected o width low nz hd tail sing
  have fit:=reflected_1234_fit o width low nz hd (sing 4) (sing 3) (sing 2) (sing 1) (sing 0)
  have sink:=top_sink D (cover_full o width low nz hd D) (sing 0).2.1
  have endData:=sink_data o width low g nz hd sink
  have ng : gauss (nodes A (tail 0))≠0:=by rw [endData.2];exact nonzero_reflected g fit.1
  exact blind_second_cubic o width low nz hd short endData.1 ng off src pair dif act level law non

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
