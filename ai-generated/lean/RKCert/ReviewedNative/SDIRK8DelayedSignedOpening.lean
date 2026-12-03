module

public import RKCert.ReviewedNative.SDIRK8FiveBankWindows
public import RKCert.ReviewedNative.SDIRK8SignedQuadraticTransfer
public import RKCert.ReviewedNative.SDIRK8SignedSingleResidual
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Profile ShiftedWords Bilateral CubicReads FrontRead RearRead TwoSiteSquare
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

abbrev signedY (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (b : Fin (s+1)→K) (g : K):=
  reverseStep A g (reverseStep A g b)
abbrev upperBeta (F : Frame A b g) :=headBeta g (rearShift A g F.p)
abbrev lateJet (F : Frame A b g) :=measured (late F) b (rearShift A g) (signedY A b g)

theorem signed_representative (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (detected : ¬∀ i,b i*D2 A i=0) :
    ∃ q∈zeroSpace A 2,∀ i,b i*q i=signedSecond A b i := by
  have term:=top_sink F.D (cover_full o w lo nz hd F.D) F.sink.2.1
  obtain ⟨a,fit⟩:=weighted_quadratic_line o w lo nz hd term
  have unit : a≠0:=fun zero=>detected (fun i=>by rw [fit,zero,zero_mul])
  refine ⟨a⁻¹ • D2 A,(zeroSpace A 2).smul_mem _ (monomialStageDefect_mem A 1),?_⟩
  intro i
  change b i*(a⁻¹*D2 A i)=_
  rw [mul_left_comm,fit,←mul_assoc,inv_mul_cancel₀ unit,one_mul]

/-- Both original neighbors give the same signed scale, since the true
strict step of the signed quadratic at either neighbor is nonzero. -/
theorem signed_donors (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    rearShift A g F.t=0 ∧ donor g (upperBeta F) (rearShift A g F.p)=0 ∧
      donor g (upperBeta F) (rearShift A g F.q)=0 := by
  have all:=cover_full o w lo nz hd F.D
  have term:=top_sink F.D all F.sink.2.1
  have left:=before_top_only o w lo nz hd F.D all F.sink F.at6.left.2
  have right:=before_top_only o w lo nz hd F.D all F.sink F.at6.right.2
  obtain ⟨live,clock⟩:=sink_data o w lo g nz hd term
  have gap : reverseStep A g (signedSecond A b) F.q≠0:=by
    rw [strict_at_neighbor right g (hd _),second_at_sink term g (hd _) clock]
    exact mul_ne_zero right.2.1 (mul_ne_zero (pow_ne_zero 2 nz) live)
  have a:=congrFun (actual_signed_beta o w lo g nz hd term left) F.q
  have v:=congrFun (actual_signed_beta o w lo g nz hd term right) F.q
  have val : upperBeta F=headBeta g (rearShift A g F.q):=
    mul_right_cancel₀ gap (a.symm.trans v)
  refine ⟨?_,?_,?_⟩
  · exact sub_eq_zero.mpr clock.symm
  · unfold donor upperBeta headBeta
    ring
  · rw [val]
    unfold donor headBeta
    ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
