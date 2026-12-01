module
public import ERK12WidthEighteenNonzeroQCoprimePaidStep
public import ERK12WidthEighteenNonzeroQCoprimeEventBudget
public import ERK12WidthEighteenNonzeroQOriginEvent
public import ERK12WidthEighteenQZeroRealModels
public import ERK12NativePaidFixedGridTwoFlags
public import ERK12NativeFixedSmallFlagEndpoint
public import ERK12NativeRealFullSmallFlagSwitch

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section

/-- Real exclusion for the sharp all-raw delayed-numerator chart
with no common real root of the fixed quintic D and the head Q.
The head length is arbitrary. The genuine numeric-zero event
forces Q(0)=0 before the independent sign comparison. -/
theorem actual_real_delayed_nonzero_coprime_false
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i∈Ret.kept)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ∙η)
    {r : ℕ} {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18 → ℝ} {α : ℝ} {Q : ℝ[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (r1 : 1≤r) (qd : Q.natDegree≤r)
    (guard : ∀ x : ℝ,originalLobattoClockD x=0 → Q.eval x≠0) : False := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let v := sharpCoprimeNumeratorEventData Q w
  let κ : ℝ→ℝ := fun x=>x/Q.eval x
  obtain ⟨M,five,model⟩ := real_original_model_root_finset
  have inside (x : ℝ) (xm : x∈M) : 0<x ∧ x<1 := real_fixed_lobatto_node_in_unit ((model x).mp xm)
  have off (x : ℝ) (xm : x∈M) : x≠0 ∧ x≠1 :=
    ⟨ne_of_gt (inside x xm).1,ne_of_lt (inside x xm).2⟩
  have nz (x : ℝ) (xm : x∈M) : κ x≠0 := div_ne_zero (off x xm).1 (guard x ((model x).mp xm))
  have sufficient := actual_delayed_coprime_event_budget strict ho f6 allRaw Ret C keepEarly late
    line head rank core rel (fun x _ h=>guard x h)
  change 6+r≤(clockBlockEventSet c U v cut.val).card at sufficient
  have paid : LiteralPaidFixedGrid c U v cut M κ (r+4) := by
    intro i o oc step fresh changeSet s size
    have ic : i≤cut := (show i≤o from by change i.val≤o.val; omega).trans oc
    exact actual_delayed_coprime_paid_numerator_step strict ho f6 allRaw ic oc
      (by omega) late line pure head core rel r1 qd five model (fun x h=>(off x h).1)
      (fun x h=>guard x ((model x).mp h)) fresh size rfl changeSet
  obtain ⟨a,t,Z,different,aEnd,tEnd,znz,⟨F⟩,⟨G⟩⟩ :=
    literal_paid_fixed_grid_two_full_flags five (fun x h=>(model x).mp h) (fun x h=>(off x h).1)
      nz (by omega) (by omega) paid
  have first := fixed_full_support_small_flag_shift_endpoint five (fun x h=>(model x).mp h)
    off (by decide : 1≤2 ∧ 2≤2) znz F
  have secondNZ (x : ℝ) (xm : x∈M) : (x-a)*Z x≠0 := by
    have xa : x≠a := by
      rcases first with e|e
      · rw [e]; exact (off x xm).1
      · rw [e]; exact (off x xm).2
    exact mul_ne_zero (sub_ne_zero.mpr xa) (znz x xm)
  have second := fixed_full_support_small_flag_shift_endpoint five (fun x h=>(model x).mp h)
    off (by decide : 1≤1 ∧ 1≤2) secondNZ G
  have origin : (0:ℝ)∈sharpCoprimeNumeratorEvents A b w Q cut := by
    rcases first with e|e
    · exact e ▸ aEnd
    rcases second with e'|e'
    · exact e' ▸ tEnd
    · exact (different (e'.trans e.symm)).elim
  have Qzero : Q.eval 0=0 :=
    ((sharp_coprime_numerator_origin_event_iff A b w Q cut).mp origin).1
  -- The actual origin requirement is established independently above;
  -- both endpoint profiles nevertheless have incompatible real signs.
  exact real_fixed_full_small_flag_switch_false five model different znz F G

#print axioms actual_real_delayed_nonzero_coprime_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
