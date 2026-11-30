module
public import ERK12WidthEighteenQZeroConstantMatching
public import ERK12WidthEighteenPrefixTwoReads
public import ERK12WidthEighteenAllRawEarlyModel
public import ERKNativeTwoReadCapacity
public import ERKNativeRootBudgetSum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- No true fixed model constant can miss the measured original
prefix in the genuine Q=0 all-raw sharp chart. This conclusion is
about the whole set of actual one-clock measurements, not yet the
chronological orientation of each first mixed opening. -/
theorem actual_qzero_no_missing_model_constant
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept) (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (room : M.card≤5) (model : ∀ a : K,a∈M ↔ originalLobattoClockD a=0)
    {γ : K} (trueRoot : originalLobattoClockD γ=0) :
    ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ cut.val := by
  intro missing
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let E := treeSpace A 6
  let f := cardinalInput γ
  let J := primitive f
  let obs := M.filter (fun a=>¬blockMatch c 1 G a cut.val)
  have few : obs.card≤4 := by
    have γM := (model γ).mpr trueRoot
    have sub : obs⊆M.erase γ := by
      intro a h
      obtain ⟨m,no⟩ := Finset.mem_filter.mp h
      have off : a≠γ := by intro e; rw [e] at no; exact no missing
      exact Finset.mem_erase.mpr ⟨off,m⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem γM] at count
    omega
  obtain ⟨v,vG,P,Pd,trace⟩ :=
    actual_qzero_missing_model_paid_shadow strict ho f6 allRaw late line head core Qzero trueRoot missing
  have primitiveNZ (a : K) (hr : originalLobattoClockD a=0) : J.eval a≠0 :=
    cardinal_input_primitive_nonzero γ a trueRoot hr
  have atZero : J.eval 0=0 := by
    rw [←coeff_zero_eq_eval_zero,primitive_coeff_zero]
  have Pnz : P≠0 := by
    intro zero
    obtain ⟨i,early,_,live,_,_,Droot⟩ :=
      actual_all_raw_early_live_model_detector strict ho f6 allRaw Ret C spill
    let a := nodes A i
    let x : ClockSite c := clockLabel c i
    let L := sharpPrefixFibreRead A cut x
    have no : ¬blockMatch c 1 G a cut.val := by
      rintro ⟨u,hu,read⟩
      have raw := (mem_sharpRawAnchoredBalanced.mp hu).1.1
      have z := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left live
      have readI := read i early rfl
      rw [z,Pi.one_apply] at readI
      exact zero_ne_one readI
    have rel := sharp_paid_shadow_fibre_relation (A:=A) cut x trace
    have rel0 : J.eval (x:K) • L 1=L v := by simpa [zero] using rel
    have nz : J.eval (x:K)≠0 := primitiveNZ a Droot
    have I := scalar_clear_of_paid_zero_head (Submodule.mem_map_of_mem vG) nz rel0
    exact no ((sharp_blockMatch_iff_fibre_read cut x G 1).mpr I)
  have pdeg : P.natDegree≤r := Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt Pnz).mpr Pd)
  let Eearly := E.map (physicalPrefixMask cut)
  let Gearly := G.map (physicalPrefixMask cut)
  let d : ClockSite c → ℕ := fun x=>
    finrank K (clockFiberColumns c Eearly x)-finrank K (clockFiberColumns c Gearly x)
  have caps (x : ClockSite c) : d x≤(if (x:K)∈obs then 1 else 0)+
      (if P.eval (x:K)=0 then 1 else 0)+(if (x:K)=0 then 1 else 0) := by
    let L := sharpPrefixFibreRead A cut x
    let U := G.map L
    have shape : E.map L≤(U ⊔ K∙L 1) ⊔ K∙L w :=
      actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x
    have vU : L v∈U := Submodule.mem_map_of_mem vG
    have rel : J.eval (x:K) • L 1=L v+P.eval (x:K) • L w :=
      sharp_paid_shadow_fibre_relation cut x trace
    have headIf (vC : J.eval (x:K) • L 1∈U) (root : P.eval (x:K)≠0) : L w∈U :=
      head_clear_of_paid_relation vU vC root rel
    have e1 : E.map L=clockFiberColumns c Eearly x := sharpPrefixFibreRead_columns cut x E
    have e2 : U=clockFiberColumns c Gearly x := sharpPrefixFibreRead_columns cut x G
    change finrank K (clockFiberColumns c Eearly x)-finrank K (clockFiberColumns c Gearly x)≤_
    rw [←e1,←e2]
    by_cases seen : (x:K)∈obs
    · have hr : originalLobattoClockD (x:K)=0 := (model _).mp (Finset.mem_filter.mp seen).1
      exact (two_vector_capacity_of_scalar_relation shape vU (primitiveNZ _ hr) rel).trans
        (by rw [ite_eq_left seen];omega)
    · by_cases zero : (x:K)=0
      · by_cases root : P.eval (x:K)=0
        · refine (two_vector_capacity shape).trans ?_
          rw [ite_eq_left root,ite_eq_left zero]
          omega
        · have jt : J.eval (x:K) • L 1∈U := by
            have jZero : J.eval (x:K)=0 := by rw [zero,atZero]
            rw [jZero,zero_smul]
            exact U.zero_mem
          have done := two_vector_capacity_of_head_clear shape (headIf jt root)
          exact done.trans (by rw [ite_eq_right seen,ite_eq_right root,ite_eq_left zero])
      · have constHit : blockMatch c 1 G (x:K) cut.val := by
          by_cases selected : originalLobattoClockD (x:K)=0
          · by_contra no
            exact seen (Finset.mem_filter.mpr ⟨(model _).mpr selected,no⟩)
          · exact actual_qzero_nonmodel_constant_matches core late Qzero zero selected
        have I : L 1∈U := (sharp_blockMatch_iff_fibre_read cut x G 1).mp constHit
        by_cases root : P.eval (x:K)=0
        · exact (two_vector_capacity_of_scalar_clear shape I).trans (by rw [ite_eq_right seen,ite_eq_left root,ite_eq_right zero])
        · have R := two_vector_capacity_of_both_clear shape I
            (headIf (U.smul_mem (J.eval (x:K)) I) root)
          simp only [ite_eq_right seen,ite_eq_right root,ite_eq_right zero,zero_add]
          exact R.le
  have upper := finite_observation_root_capacity (fun x : ClockSite c=>(x:K))
    (fun _ _ e=>Subtype.ext e) d obs P Pnz pdeg caps
  have sumEq : (∑ x : ClockSite c,d x)=
      cut.val-finrank K (G.map (restrictStageColumns (Finset.Iio cut))) :=
    actual_sharp_prefix_local_noncore_exact strict ho f6 cut
  have lower := sharp_original_prefix_noncore_budget Ret C keepEarly rank
  change (6+r)+finrank K (G.map (restrictStageColumns (Finset.Iio cut))) ≤ cut.val-1 at lower
  rw [sumEq] at upper
  omega

#print axioms actual_qzero_no_missing_model_constant

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
