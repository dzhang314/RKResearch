module

public import RKCert.ReviewedNative.SDIRK8DelayedSignedOpening
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Profile ShiftedWords Bilateral CubicReads FrontRead RearRead TwoSiteSquare
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

/-- The genuine signed square is evaluated through a forward pure
representative on the entire table, never through rowwise reciprocals. -/
theorem signed_five_square (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (detected : ¬∀ i,b i*D2 A i=0) :
    gate (lateJet F) g (upperBeta F) (rearShift A g F.five) (rearShift A g F.four)=0 := by
  let Y:=signedY A b g
  let r:=late F
  have all:=cover_full o w lo nz hd F.D
  obtain ⟨q,pure,fit⟩:=signed_representative F o w lo nz hd detected
  have W:=twin_graph_window o w lo nz hd F.sink F.at6 F.at5.2.1
  have yt : Y F.t=0:=W.at0 _
  have yp : Y F.p=0:=by change reverseStep A g (reverseStep A g b) F.p=0;rw [W.left,W.at0,mul_zero]
  have yq : Y F.q=0:=by change reverseStep A g (reverseStep A g b) F.q=0;rw [W.right,W.at0,mul_zero]
  obtain ⟨h0,hp,hq⟩:=signed_donors F o w lo nz hd
  have n : F.five≠F.four:=by
    intro hit
    have t:=F.at5.2.1
    have v:=F.at4.2.1
    rw [hit] at t
    omega
  have first:=actual_first_signed o w lo g nz hd
  have v:=(bank_pay (g:=g) o (nodes A F.two) (nodes A F.five)).2
  have paid:=mem_silent.mp (weighted_silent o (by decide : 4+3+1≤8) (zeroSpace_mul pure pure)) _ v
  apply gate_zero (q:=q) n
  · intro i
    have eq:=second_recenter A b g i first
    rw [←first,←fit] at eq
    change b i*(q i-headBeta g (rearShift A g i))=2*reverseStep A g (reverseStep A g b) i
    linear_combination eq
  · change (∑ i,r i*b i*(q i)^2)=0
    change (∑ i,(b i*(q i*q i))*r i)=0 at paid
    simpa only [pow_two,mul_comm,mul_left_comm,mul_assoc] using paid
  · intro i live nx ny
    rcases late_support F all live with e|e|e|e|e
    · exact Or.inl (e ▸ h0)
    · exact Or.inr (e ▸ hp)
    · exact Or.inr (e ▸ hq)
    · exact (nx e).elim
    · exact (ny e).elim
  · intro i nx ny
    by_cases z : r i=0
    · exact mul_eq_zero_of_left z _
    rcases late_support F all z with e|e|e|e|e
    · exact mul_eq_zero_of_right _ (e ▸ yt)
    · exact mul_eq_zero_of_right _ (e ▸ yp)
    · exact mul_eq_zero_of_right _ (e ▸ yq)
    · exact (nx e).elim
    · exact (ny e).elim

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
