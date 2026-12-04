module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningSignedIncidence
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The actual signed accelerator and its follower do not see the
literal source in the source-only ordinary defect branch. All uses of
the original order equations are explicit in the word budget. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words
open ShiftedWords ShiftedProbes RearRead CubicReads
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem paid_word_on_zero {m p : ℕ} (o : HasOrder p A b) (w : List (Letter K))
    (pays : m+1+w.length≤p) {q : Fin s→K} (pure : q∈zeroSpace A m) :
    reading A b w q=0 := by
  have cut : zeroSpace A m≤(reading A b w).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,same,paid,rfl⟩
    change reading A b w (normTree A x-normTree A y)=0
    have px : (x.order:ℕ)+w.length≤p:=by omega
    have py : (y.order:ℕ)+w.length≤p:=by rw [←same];exact px
    rw [map_sub,reading_normTree o w x px,reading_normTree o w y py,same,sub_self]
  exact cut pure

private theorem rear_on_zero (F : Frame A b g) (o : HasOrder 8 A b)
    {m : ℕ} (pays : m+1+2≤8) {q : Fin s→K} (pure : q∈zeroSpace A m) :
    F.rearHead ⬝ᵥ q=0 := by
  change DepthEight.Accelerated.low A b g F.u ⬝ᵥ q=0
  rw [DepthEight.Accelerated.rear_expansion]
  have a:=paid_word_on_zero o (DepthEight.Accelerated.dualMark g F.u) pays pure
  have d:=paid_word_on_zero o (DepthEight.Accelerated.twiceHop g) pays pure
  rw [a,d,mul_zero,mul_zero,sub_self]

theorem signed_heads_at_source (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0) :
    oppositeAccelerator F (F.spine.node 0)=0 ∧ oppositeFollower F (F.spine.node 0)=0 := by
  let p:=F.spine.node 0
  let q : Fin s→K:=Pi.single p (1:K)
  have unit : q∈zeroSpace A 2 := by
    have paid:=(zeroSpace A 2).smul_mem ((g^2)⁻¹) (monomialStageDefect_mem A 1)
    have eq : q=(g^2)⁻¹ • D2 A := by
      funext i
      by_cases h : i=p
      · rw [h]
        change (Pi.single p (1:K) : Fin s→K) p=(g^2)⁻¹*D2 A p
        rw [Pi.single_eq_same,show D2 A p=g^2 from (forward_three F o lo ng hd).1,
          inv_mul_cancel₀ (pow_ne_zero 2 ng)]
      · change (Pi.single p (1:K) : Fin s→K) i=(g^2)⁻¹*D2 A i
        rw [Pi.single_eq_of_ne h,sourceOnly i h,mul_zero]
    exact eq.symm ▸ paid
  have h0:=rear_on_zero F o (by decide : 2+1+2≤8) unit
  change F.rearHead ⬝ᵥ Pi.single p (1:K)=0 at h0
  rw [dotProduct_single_one] at h0
  have h1:=rear_on_zero F o (by decide : 3+1+2≤8) (FivePrefix.hop_zero A g unit)
  have flip:=DepthEight.Accelerated.pull_hop A g q F.rearHead
  rw [act_hop,fw,pow_one] at flip
  change F.rearHead ⬝ᵥ (edgeMatrix A g *ᵥ q)=
    reverseStep A g F.rearHead ⬝ᵥ Pi.single p (1:K) at flip
  rw [dotProduct_single_one] at flip
  have hOne:reverseStep A g F.rearHead p=0:=flip.symm.trans h1
  constructor
  · change oppositeAccelerator F p=0
    rw [actual_opposite_accelerator F ng,Pi.smul_apply,h0,smul_zero]
  · change oppositeFollower F p=0
    unfold oppositeFollower oppositeStep
    rw [actual_opposite_accelerator F ng,LinearMap.smul_apply,map_smul,
      Pi.smul_apply,Pi.smul_apply,hOne,smul_zero,smul_zero]

omit [CharZero K] in
theorem actual_opposite_follower (F : Frame A b g) (ng : g≠0) :
    oppositeFollower F=(2/g^6) • reverseStep A g F.rearHead := by
  unfold oppositeFollower oppositeStep
  rw [actual_opposite_accelerator F ng,LinearMap.smul_apply,map_smul,smul_smul]
  congr 1
  field_simp [ng]

omit [CharZero K] in
/-- The actual row support bounds use path chronology, with no
restriction on equal clocks or on individually silent rows. -/
theorem signed_heads_support (F : Frame A b g) (ng : g≠0) (h : F.Ends) :
    F.cover.Row 6 (oppositeAccelerator F) ∧ F.cover.Row 5 (oppositeFollower F) := by
  have follow : F.cover.Row 5 (reverseStep A g F.rearHead):=by
    rw [←row_one_is_step]
    exact F.cover.row_power (c:=5) (n:=1) h.rear
  rw [actual_opposite_accelerator F ng,actual_opposite_follower F ng]
  refine ⟨fun i live=>h.rear i ?_, fun i live=>follow i ?_⟩
  · exact fun z=>live (by rw [Pi.smul_apply,z,smul_zero])
  · exact fun z=>live (by rw [Pi.smul_apply,z,smul_zero])

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
