module
public import ERK12WidthEighteenCommonCardinalPayment
public import ERK12WidthEighteenAllRawEarlyModel
public import ERK12WidthEighteenQZeroRawOpening

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At a measured original cut with an actual early living fixed
model row, a localized common cardinal cannot clear its own block.
This uses only ordinary HasOrder paid on the original rows and
the nonzero fixed primitive; the event count is not used. -/
theorem actual_common_cardinal_loud_on_living_prefix
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α γ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    {i : Fin 18} (early : i<cut) (live : b i≠0)
    (seenRoot : originalLobattoClockD (nodes A i)=0) :
    ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ cut.val := by
  intro passes
  have wS := actual_chain_head_mem (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r
  rw [←head,←actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw] at wS
  have ww : w i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp (Submodule.mem_inf.mp wS).2 i)).resolve_left live
  obtain ⟨R,_,reads⟩ := actual_common_cardinal_paid_read strict ho f6 allRaw
    (le_refl cut) (Nat.le_succ _) late line pure head core rel root pd deflated passes
  obtain ⟨v,vU,trace⟩ := reads (nodes A i)
  have vv : v i=0 := (mul_eq_zero.mp
    (mem_ghostSpace.mp (mem_sharpRawAnchoredBalanced.mp vU).1.1 i)).resolve_left live
  have e := trace i early rfl
  simp only [vv,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,ww,mul_zero,sub_zero] at e
  exact cardinal_input_primitive_nonzero γ (nodes A i) root seenRoot e.symm

/-- The genuine measured cut has the requisite early living model
row for every common-root multiplicity pattern, including all five
shared roots. No argument about when an event is detected is used. -/
theorem actual_common_cardinal_loud_on_true_measured_cut
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q)) :
    ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ cut.val := by
  obtain ⟨i,early,_,live,_,_,actual⟩ :=
    actual_all_raw_early_live_model_detector strict ho f6 allRaw Ret cutData spill
  change originalLobattoClockD (nodes A i)=0 at actual
  exact actual_common_cardinal_loud_on_living_prefix strict ho f6 allRaw late line pure head
    core rel root pd deflated early live actual

#print axioms actual_common_cardinal_loud_on_living_prefix
#print axioms actual_common_cardinal_loud_on_true_measured_cut
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
