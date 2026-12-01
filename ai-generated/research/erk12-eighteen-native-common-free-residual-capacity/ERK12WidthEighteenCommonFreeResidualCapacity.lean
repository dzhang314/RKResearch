module
public import ERK12WidthEighteenCommonFreeResidualForeign
public import ERK12WidthEighteenCommonOpeningOverrun
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A real remaining common physical opening prevents residual
degree overrun now. Every residual event is ordinary while a free
common exists, by the earlier literal no-missing fixed proof. -/
theorem actual_common_free_residual_degree_capacity
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut hist : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (spill : ActualSharpLateSpill A b cut) (prior : hist≤cut)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M)
    (common : ∀ x : K,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (debt : q.natDegree+J.card≤r)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w) hist.val
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) hist.val
    (J \ O).Nonempty → B.card+J.card≤r+5 := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w) hist.val
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) hist.val
  intro remaining
  obtain ⟨γ,read⟩ := remaining
  obtain ⟨inJ,notO⟩ := Finset.mem_sdiff.mp read
  have still : blockMatch c w U γ hist.val :=
    not_not.mp (fun fail=>notO (mem_common_opening_event.mpr ⟨inJ,fail⟩))
  have γ0 : γ≠0 := by
    have h := ((common γ).mp inJ).1
    intro zero
    rw [zero] at h
    norm_num [originalLobattoClockD] at h
  have foreign := actual_common_free_residual_events_are_foreign strict ho f6 allRaw
    (late.mono prior) line pure head core rel qd J common ties inJ still
  have ordinary (x : K) (xb : x∈B) : x∉J ∧ x∈sharpCoprimeNumeratorEvents A b w Q hist := by
    have off : x∉J := fun xj=>foreign x xb ((common x).mp xj).1
    exact ⟨off,mem_clock_block_event_set.mpr ((mem_ordinary_residual_event off).mp xb)⟩
  by_contra over
  change ¬(B.card+J.card≤r+5) at over
  exact actual_common_unseen_before_ordinary_overrun_false strict ho f6 allRaw Ret cutData spill
    late line pure head core rel qd M J five sub common ds qs debt inJ γ0 still B ordinary (by omega)

#print axioms actual_common_free_residual_degree_capacity
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
