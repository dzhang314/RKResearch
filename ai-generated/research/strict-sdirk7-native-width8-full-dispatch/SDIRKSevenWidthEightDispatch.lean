module
public import SDIRKSevenAllLiveEight
public import SDIRKSevenGhostHiddenReduction
public import SDIRKSevenHiddenSpectralData
public import SDIRKSevenFourClockFinalGActual
public import SDIRKSevenFourClockRearA16Actual
public import SDIRKSevenFourClockRearZ9Actual

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open RKResearch.Certified.MixedResidue RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix
set_option autoImplicit false

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

structure FourLiveClockReplays : Prop where
  ghostFrontZ : fourClockGZPass fourClockGZExact=true
  ghostTails : fourGTailPassed=true
  ghostNorm : fourGUnitNorm≠0
  ghostFrontA : fourGUnitPassed fourGUnitInverse fourGUnitNorm=true
  arithmeticRear : RearA16Replays
  zeroTapRear : RearZ9Replays

theorem no_actual_four_live_width_eight_of_replays (w : FourLiveClockReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {T : Finset K} (cap : T.card≤4) (cover : ∀ i : Fin 8,b i≠0 → nodes A i∈T) : False := by
  by_cases b5 : b 5=0
  · exact no_actual_four_live_final_G_of_replays
      w.ghostFrontZ w.ghostTails w.ghostNorm w.ghostFrontA ho ha hd hγ cap cover b5
  · rcases actual_rear_phase ho ha hd hγ b5 with z|a
    · exact no_actual_four_live_rear_Z_of_replays w.zeroTapRear ho ha hd hγ cap cover b5 z
    · exact no_actual_four_live_rear_A_of_replays w.arithmeticRear ho ha hd hγ cap cover ⟨b5,a.tapLive⟩

structure WidthEightGhostReplays : Prop where
  visible : VisibleGhostExactReplays
  mixed : allPassed=true
  repeats : repeatPassed=true
  singular : SingularGhostAllReplays
  hiddenSimple : HiddenSimpleReplays
  hiddenArithmetic : hiddenASpectralPassed exactHiddenASpectral=true
  four : FourLiveClockReplays

/-- Standard-only dispatch for a genuine zero output weight. All
physical premises except original order, lower triangularity and common
nonzero diagonal are deduced or split internally. Only exact arithmetic
replays are inputs to the proof contract. -/
theorem no_actual_zero_weight_width_eight_of_replays (w : WidthEightGhostReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (ghost : 0<(ghostSet b).card) : False := by
  obtain ⟨_,T,c,t⟩ := actual_ghost_at_most_four_live_labels_of_replays w.singular
    w.visible w.mixed w.repeats w.hiddenSimple exactHiddenASpectral w.hiddenArithmetic ho ha hd hγ ghost
  exact no_actual_four_live_width_eight_of_replays w.four ho ha hd hγ c t

structure WidthEightCompleteReplays : Prop where
  activeS : AAJointSReplays
  activeJoint : AAWholeFiberReplays
  activeThirdPrimary : thirdPrimaryPassed=true
  activeThirdResidue : thirdResiduePassed=true
  activeOneExceptional : ∀ two : Bool,exceptionProjectionPassed (exceptionExact two)=true
  activeOneExceptionalResidue : ∀ two : Bool,exceptionResiduePassed two=true
  ghost : WidthEightGhostReplays

/-- Complete native width-eight original HasOrder dispatch with standard
axioms and explicit exact replay hypotheses. No weight, clock, sign,
stage visibility, algebraic leader, or reverse order assumption is
imposed on the proposed method. -/
theorem no_actual_width_eight_order_seven_of_replays (w : WidthEightCompleteReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : False := by
  classical
  by_cases live : ∀ i,b i≠0
  · exact no_actual_all_live_width_eight_of_replays w.activeS w.activeJoint
      w.activeThirdPrimary w.activeThirdResidue w.activeOneExceptional
      w.activeOneExceptionalResidue w.ghost.mixed w.ghost.repeats ho ha hd hγ live
  · obtain ⟨i,h⟩ := not_forall.mp live
    have h0 : b i=0 := Classical.not_not.mp h
    have some : 0<(ghostSet b).card := Finset.card_pos.mpr ⟨i,mem_ghostSet.mpr h0⟩
    exact no_actual_zero_weight_width_eight_of_replays w.ghost ho ha hd hγ some

#print axioms no_actual_four_live_width_eight_of_replays
#print axioms no_actual_zero_weight_width_eight_of_replays
#print axioms no_actual_width_eight_order_seven_of_replays
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
