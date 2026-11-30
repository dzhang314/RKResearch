module
public import ERK12WidthEighteenQZeroCoreForeignBound
public import ERK12WidthEighteenRawFibreOneDebit
public import ERKNativeRankFourCompletionCapacity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def sharpLocalNoncoreDebit (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (cut : Fin 18) (x : ClockSite (nodes A)) : ℕ :=
  finrank K ((treeSpace A 6).map (sharpPrefixFibreRead A cut x))-
    finrank K ((sharpRawAnchoredBalanced A b).map (sharpPrefixFibreRead A cut x))

theorem sharp_local_noncore_debit_total
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (cut : Fin 18) :
    (∑ x : ClockSite (nodes A),sharpLocalNoncoreDebit A b cut x)=
      cut.val-finrank K ((sharpRawAnchoredBalanced A b).map (restrictStageColumns (Finset.Iio cut))) := by
  let c := nodes A
  let V := (treeSpace A 6).map (physicalPrefixMask cut)
  let U := (sharpRawAnchoredBalanced A b).map (physicalPrefixMask cut)
  have same (x : ClockSite c) : sharpLocalNoncoreDebit A b cut x=
      finrank K (clockFiberColumns c V x)-finrank K (clockFiberColumns c U x) := by
    unfold sharpLocalNoncoreDebit
    rw [sharpPrefixFibreRead_columns,sharpPrefixFibreRead_columns]
  have total : (∑ x : ClockSite c,(finrank K (clockFiberColumns c V x)-
      finrank K (clockFiberColumns c U x)))=
      cut.val-finrank K ((sharpRawAnchoredBalanced A b).map (restrictStageColumns (Finset.Iio cut))) :=
    actual_sharp_prefix_local_noncore_exact (A:=A) (b:=b) strict ho f6 cut
  exact (Finset.sum_congr rfl (fun x _=>same x)).trans total

/-- In the Q=0 head-length-four chart at least three distinct
true model labels have two independent measured reads over U.
No timing of a particular model opening or extra mark is assumed. -/
theorem actual_qzero_rank_four_three_completed_models
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (4+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+4=5)
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (model : ∀ a : K,a∈M ↔ originalLobattoClockD a=0) :
    3≤(Finset.univ.filter
      (fun x : ClockSite (nodes A)=>(x:K)∈M ∧ 2≤sharpLocalNoncoreDebit A b cut x)).card := by
  let c := nodes A
  let d : ClockSite c → ℕ := sharpLocalNoncoreDebit A b cut
  let G := sharpRawAnchoredBalanced A b
  let F := ((Finset.Iio cut).image c).filter (fun a=>a≠0 ∧ a∉M)
  have foreign : F.card≤1 := by
    have bound := actual_qzero_distinct_nonzero_foreign_le_core_rank core late Qzero F (by
      intro a ha
      obtain ⟨there,a0,other⟩ := Finset.mem_filter.mp ha
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp there
      exact ⟨a0,fun root=>other ((model a).mpr root),i,Finset.mem_Iio.mp hi,eq⟩)
    change F.card≤finrank K G at bound
    change finrank K G+4=5 at rank
    omega
  have lower : 11≤∑ x : ClockSite c,d x := by
    have bound := sharp_original_prefix_noncore_budget Ret C keepEarly rank
    change (6+4)+finrank K (G.map (restrictStageColumns (Finset.Iio cut))) ≤ cut.val-1 at bound
    have sum := sharp_local_noncore_debit_total strict ho f6 cut
    change (∑ x : ClockSite c,d x)=cut.val-finrank K
      (G.map (restrictStageColumns (Finset.Iio cut))) at sum
    rw [sum]
    omega
  apply rank_four_model_completion_count (fun x : ClockSite c=>(x:K)) Subtype.val_injective
    d M F five foreign lower
  intro x
  let L := sharpPrefixFibreRead A cut x
  let U := G.map L
  let E := (treeSpace A 6).map L
  have span : E≤(U ⊔ K∙L 1) ⊔ K∙L w :=
    actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x
  have cap : d x≤2 := two_vector_capacity span
  by_cases m : (x:K)∈M
  · rw [ite_eq_left m]
    by_cases two : 2≤d x
    · rw [ite_eq_left (show (x:K)∈M ∧ 2≤d x from ⟨m,two⟩)]
      omega
    · rw [ite_eq_right (show ¬((x:K)∈M ∧ 2≤d x) from fun h=>two h.2)]
      omega
  · by_cases z : (x:K)=0
    · rw [ite_eq_left z]
      omega
    · by_cases atF : (x:K)∈F
      · have constant := actual_qzero_nonmodel_constant_matches core late Qzero z
          (fun root=>m ((model _).mpr root))
        have inside : L 1∈U := (sharp_blockMatch_iff_fibre_read cut x G 1).mp constant
        have small : d x≤1 := two_vector_capacity_of_scalar_clear span inside
        rw [ite_eq_left atF]
        omega
      · have absent (i : Fin 18) (early : i<cut) (atX : c i=(x:K)) : False := by
          apply atF
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨i,Finset.mem_Iio.mpr early,atX⟩,z,m⟩
        have allZero (v : Fin 18→K) : L v=0 := by
          funext i
          have same : c i.val=(x:K) := congrArg Subtype.val i.property
          have after : ¬i.val<cut := fun early=>absent i.val early same
          exact sharpPrefixFibreRead_apply cut x v i |>.trans (ite_eq_right after)
        have onlyZero : E≤⊥ := by
          rintro _ ⟨v,_,rfl⟩
          rw [Submodule.mem_bot]
          exact allZero v
        have ed : finrank K E=0 := Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr onlyZero)
        have dz : d x=0 := by
          change finrank K E-finrank K U=0
          rw [ed,Nat.zero_sub]
        rw [dz]
        exact Nat.zero_le _

#print axioms sharp_local_noncore_debit_total
#print axioms actual_qzero_rank_four_three_completed_models

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
