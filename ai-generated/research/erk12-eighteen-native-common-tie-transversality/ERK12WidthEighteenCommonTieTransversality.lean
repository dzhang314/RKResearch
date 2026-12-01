module
public import ERK12WidthEighteenCommonCardinalExits
public import ERK12WidthEighteenCommonCardinalLivingRead
public import ERKNativeBlockMatchFirstFailure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A loud-headed actual common-clock tie never contains the
true zero-numerator cardinal input, even when only one independent
read remains at the final measured cut. Either the tie fails at
a literal subsequent row and completes, or the same tie would
make the localized input clear the whole measured cut. -/
theorem actual_common_tie_is_transverse_to_localized_cardinal
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut base : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (spill : ActualSharpLateSpill A b cut) (before : base≤cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ z : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (tie : blockMatch (nodes A) (1-z • w) (sharpRawAnchoredBalanced A b) γ base.val)
    (loud : ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ base.val) :
    ¬blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ base.val := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let f := (cardinalInput γ).eval γ
  intro localized
  have q := (blockMatch_two_feature_read_with_tie tie loud f (p.eval γ)).mp localized
  have headRead : p.eval γ=-(f*z) := by linear_combination q
  have eq : f • (1:Fin 18→K)+p.eval γ • w=f • (1-z • w) := by
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,headRead,Pi.one_apply,smul_eq_mul]
    ring
  have last : ¬blockMatch c (1-z • w) U γ cut.val := by
    intro t
    have test := blockMatch_smul_read f t
    rw [←eq] at test
    exact actual_common_cardinal_loud_on_true_measured_cut strict ho f6 allRaw Ret cutData spill
      late line pure head core rel root pd deflated test
  obtain ⟨i,o,ib,oc,step,_,wasTie,failed⟩ := literal_first_block_match_failure before tie last
  have io : i≤o := by change i.val≤o.val; omega
  have indep := first_tie_failure_forces_independent_read (ib.trans io) tie loud failed
  have pre := blockMatch_smul_read f wasTie
  rw [←eq] at pre
  exact actual_common_cardinal_cannot_reach_completed_model strict ho f6 allRaw io (by omega)
    (late.mono oc) line pure head core rel root root pd deflated pre indep

#print axioms actual_common_tie_is_transverse_to_localized_cardinal
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
