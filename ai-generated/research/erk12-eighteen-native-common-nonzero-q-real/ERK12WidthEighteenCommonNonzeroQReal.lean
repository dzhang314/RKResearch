module
public import ERK12WidthEighteenCommonZeroFreeReal
public import ERK12WidthEighteenCommonOneFreeCentralFalse
public import ERK12WidthEighteenCommonCentralTwoFalse
public import ERK12WidthEighteenCommonOpeningScheme
public import ERK12WidthEighteenCommonTwoEventBudget
public import ERK12WidthEighteenQZeroRealModels

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Original real sharp all-raw width-18 nonzero delayed numerator.
Every actual multiplicity pattern of shared D/Q roots is allowed.
The two central events are selected by the true original rank sum;
the at-most-one theorem leaves the independently paid zero/free-one
exits. No ordinary order on a projection or reversal is used. -/
theorem actual_real_sharp_all_raw_nonzero_delayed_numerator_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i∈Ret.kept) (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ∙η)
    {r : ℕ} {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18→ℝ} {α : ℝ} {Q : ℝ[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (Qne : Q≠0) (qd : Q.natDegree≤r) (r1 : 1≤r) : False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  obtain ⟨M,five,model⟩ := real_original_model_root_finset
  let J := trueCommonClockSet M Q
  have subset : J⊆M := fun _ h=>(mem_true_common_clock_set.mp h).1
  have m0 (a : ℝ) (am : a∈M) : a≠0 :=
    ne_of_gt (real_fixed_lobatto_node_in_unit ((model a).mp am)).1
  have root (a : ℝ) (am : a∈M) : originalLobattoClockD a=0 := (model a).mp am
  have common (a : ℝ) : a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0 := by
    change a∈trueCommonClockSet M Q ↔ _
    rw [mem_true_common_clock_set,model a]
  have ds := original_deflated_D_split M J subset five root
  obtain ⟨q,qs,_,deg,_,guard⟩ := common_clock_head_deflation M m0 Q Qne
  change Q=finiteClockFactors J*q at qs
  change J.card+q.natDegree=Q.natDegree at deg
  change ∀ a∈M \ J,q.eval a≠0 at guard
  have debt : q.natDegree+J.card≤r := by omega
  obtain ⟨z,ties,doneAndPivot⟩ := actual_common_opening_scheme strict ho f6 allRaw Ret cutData spill
    late line pure head core rel qd M J (fun a aj=>m0 a (subset aj)) (fun a aj=>(common a).mp aj) ds qs
  have pivot (a : ℝ) (aj : a∈J) : q.eval a-a*(originalDeflatedD M J).eval a*z a≠0 :=
    (doneAndPivot a aj).2
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  have total : 6+r≤(O cut.val).card+(B cut.val).card := actual_common_split_event_budget strict ho f6
    allRaw Ret cutData keepEarly late line head rank core rel J common ties
  obtain ⟨i,o,j,p,io,oj,jp,pc,jump,leap,ni,no,nj,np,op,bp⟩ :=
    literal_two_clock_central_transitions (c:=c) (U:=U) (v:=commonOpeningFeature J w)
      (w:=commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut r
      (fun i _=>common_two_clock_events_no_double_jump ties (sharpCoprimeNumeratorEventData Q w) i)
      (show r+4≤(O cut.val).card+(B cut.val).card by omega)
  have room : (J \ O j.val).card≤1 := actual_common_central_unseen_card_le_one strict ho f6 allRaw Ret
    cutData spill pc leap late line pure head core rel qd M J five subset m0 root common ds qs guard
    ties pivot r1 debt nj np
  have lateP := late.mono pc
  by_cases f0 : (J \ O j.val).card=0
  · have empty : J \ O j.val=∅ := Finset.card_eq_zero.mp f0
    have all : O j.val=J := by
      refine Finset.Subset.antisymm (fun _ h=>(mem_common_opening_event.mp h).1) ?_
      intro a aj
      by_contra absent
      have mem : a∈J \ O j.val := Finset.mem_sdiff.mpr ⟨aj,absent⟩
      rw [empty] at mem
      exact Finset.notMem_empty _ mem
    exact actual_real_common_zero_free_central_false strict ho f6 allRaw io oj jp jump leap lateP line
      pure head core rel qd M J five subset model common ds qs guard ties pivot r1 debt
      ni no nj np op bp all
  have one : (J \ O j.val).card=1 := by omega
  obtain ⟨γ,shape⟩ := Finset.card_eq_one.mp one
  exact actual_common_one_free_central_false strict ho f6 allRaw io oj jp jump leap lateP line pure head
    core rel qd M J five subset m0 root common ds qs guard ties pivot r1 debt ni no nj np op bp shape

/-- The same verified chart forces its actual chosen delayed
head polynomial to be identically zero. This is a normalization
used by the separately scoped Q=0 case classification. -/
theorem actual_real_sharp_all_raw_delayed_numerator_eq_zero
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i∈Ret.kept) (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ∙η)
    {r : ℕ} {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18→ℝ} {α : ℝ} {Q : ℝ[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (qd : Q.natDegree≤r) (r1 : 1≤r) : Q=0 := by
  by_contra nz
  exact actual_real_sharp_all_raw_nonzero_delayed_numerator_false strict ho f6 allRaw Ret cutData
    keepEarly spill late line pure head rank core rel nz qd r1

#print axioms actual_real_sharp_all_raw_nonzero_delayed_numerator_false
#print axioms actual_real_sharp_all_raw_delayed_numerator_eq_zero
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
