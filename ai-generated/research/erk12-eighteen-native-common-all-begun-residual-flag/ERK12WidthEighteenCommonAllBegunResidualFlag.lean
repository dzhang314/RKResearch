module
public import ERK12WidthEighteenCommonScalarTransition

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Once all shared heads have actually opened, a true residual
event pays a forward scalar flag with no free inputs or outputs.
The seed may still have zeros from earlier residuals; the lemma
does not assume full fixed-model support. -/
theorem actual_common_all_begun_residual_flag
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {inputStop outputStop : Fin 18} (le : inputStop≤outputStop)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) {a : K} {s : ℕ} :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    let Z := clockGridWeight (sharpCommonNumeratorWeight M J q z) (B inputStop.val)
    O inputStop.val=J → O outputStop.val=J →
    a∉B inputStop.val → B outputStop.val=insert a (B inputStop.val) →
    (B inputStop.val).card+s+J.card=r+4 →
    ∀ P : K[X],P.natDegree≤s → ∃ T : K[X],T.natDegree≤s ∧
      ∀ x∈M,(primitive (anchoredGridInput M Z P)).eval x=(x-a)*Z x*T.eval x := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  let W := sharpCommonNumeratorWeight M J q z
  let Z := clockGridWeight W (B inputStop.val)
  intro _ after fresh shape budget P Pd
  change O outputStop.val=J at after
  change a∉B inputStop.val at fresh
  change B outputStop.val=insert a (B inputStop.val) at shape
  change (B inputStop.val).card+s+J.card=r+4 at budget
  let f := anchoredGridInput M Z P
  have read (x : K) (xm : x∈M) : f.eval x=Z x*P.eval x :=
    anchored_grid_input_val M Z P xm (m0 x xm)
  have inc : (B outputStop.val).card=(B inputStop.val).card+1 := by
    rw [shape,Finset.card_insert_of_notMem fresh]
  have booked : (B outputStop.val).card+s+J.card=r+5 := by omega
  obtain ⟨T,Td,pass⟩ := actual_common_paid_scalar_transition strict ho f6 allRaw le step late line
    pure head core rel M J five sub m0 common ds qs ordinaryGuard ties pivot r1 debt
    f P (anchored_grid_input_degree M five Z P) (anchored_grid_input_zero M Z P) Pd
    budget booked (fun x xm _=>read x xm)
  refine ⟨T,Td,fun x xm=>?_⟩
  have active : x∉J \ O outputStop.val := by rw [after,Finset.sdiff_self]; exact Finset.notMem_empty _
  have pay := pass x xm active
  change (primitive f).eval x=clockGridWeight W (B outputStop.val) x*T.eval x at pay
  rw [shape,clock_grid_weight_insert W (B inputStop.val) fresh] at pay
  exact pay

#print axioms actual_common_all_begun_residual_flag
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
