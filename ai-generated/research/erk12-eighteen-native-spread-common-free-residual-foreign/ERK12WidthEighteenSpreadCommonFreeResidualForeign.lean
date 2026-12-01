module
public import ERK12WidthEighteenSpreadCommonCardinalExits
public import ERKNativeCommonTwoEventClock
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A still clear common cardinal physically pays an off-own
primitive at any noncommon fixed model clock. Such a clock's
head clears via the original relation, so its constant cannot
already be loud. Together with the completed-model gate this
rules out a free axis beside any missing fixed model. -/
theorem actual_spread_common_cardinal_keeps_noncommon_model_constant_clear
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {inputStop outputStop : Fin 18} (le : inputStop≤outputStop)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ ξ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (there : originalLobattoClockD ξ=0) (noncommon : Q.eval ξ≠0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (atCommon : blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ inputStop.val) :
    blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) ξ outputStop.val := by
  have bound := actual_delayed_original_block_relation core late rel ξ
  rw [there,mul_zero,zero_smul,zero_sub,←neg_smul] at bound
  have hidden := (blockMatch_nonzero_smul_read (neg_ne_zero.mpr noncommon)).mp bound
  obtain ⟨R,_,reads⟩ := actual_spread_common_cardinal_paid_read strict ho f6 le step late line
    pure head core rel root pd deflated atCommon
  have result := blockMatch_add_read (reads ξ) (blockMatch_smul_read (R.eval ξ) hidden)
  rw [sub_add_cancel] at result
  exact (blockMatch_nonzero_smul_read (cardinal_input_primitive_nonzero γ ξ root there)).mp result

/-- As long as one true common head is still free, every
residual event is on a foreign model label. A noncommon
fixed loss or a common completion would wrongly kill a true
off-own (or diagonal) primitive already paid at the original
prefix by the free common cardinal. -/
theorem actual_spread_common_free_residual_events_are_foreign
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ : K} {Q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (J : Finset K) (common : ∀ x : K,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (free : γ∈J) (clear : blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ cut.val) :
    ∀ x∈clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut.val,
      originalLobattoClockD x≠0 := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  obtain ⟨root,Qγ⟩ := (common γ).mp free
  obtain ⟨p,pd,comp⟩ := common_cardinal_head_companion Q Qγ qd
  have one := common_head_clear_implies_scalar_clear ties free clear
  have atCommon := blockMatch_add_read (blockMatch_smul_read ((cardinalInput γ).eval γ) one)
    (blockMatch_smul_read (p.eval γ) clear)
  intro x blocked model
  by_cases inJ : x∈J
  · have breaks := (mem_common_residual_event inJ).mp blocked
    obtain ⟨i,_,_,loud,tie⟩ := ties x inJ
    have measured : i.val+1≤cut.val := by
      by_contra notYet
      exact breaks (blockMatch_of_earlier_prefix (by omega) tie)
    have independent := first_tie_failure_forces_independent_read measured tie loud breaks
    exact actual_spread_common_cardinal_cannot_reach_completed_model strict ho f6
      (le_refl cut) (Nat.le_succ _) late line pure head core rel root model pd comp atCommon independent
  · have np : Q.eval x≠0 := fun e=>inJ ((common x).mpr ⟨model,e⟩)
    have off : x≠0 := by
      intro eq
      rw [eq] at model
      norm_num [originalLobattoClockD] at model
    have bad := (mem_ordinary_residual_event inJ).mp blocked
    rw [sharpCoprimeNumeratorEventData,ite_eq_right np,ite_eq_right off] at bad
    exact bad (actual_spread_common_cardinal_keeps_noncommon_model_constant_clear strict ho f6
      (le_refl cut) (Nat.le_succ _) late line pure head core rel root model np pd comp atCommon)

#print axioms actual_spread_common_cardinal_keeps_noncommon_model_constant_clear
#print axioms actual_spread_common_free_residual_events_are_foreign
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
