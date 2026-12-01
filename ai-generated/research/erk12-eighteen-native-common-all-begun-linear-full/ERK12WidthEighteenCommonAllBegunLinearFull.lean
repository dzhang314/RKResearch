module
public import ERK12WidthEighteenCommonAllBegunEmptySupport

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- An all-begun central residual step with one paid polynomial
degree must have full actual model support. Proper nonempty
support uses the anchored linear scalar exit; empty support is
paid at the earlier literal last fixed loss. -/
theorem actual_common_all_begun_linear_full_support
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
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (model : ∀ a∈M,originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) {a : K} :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    let Z := clockGridWeight (sharpCommonNumeratorWeight M J q z) (B inputStop.val)
    O inputStop.val=J → O outputStop.val=J →
    a∉B inputStop.val → B outputStop.val=insert a (B inputStop.val) →
    (B inputStop.val).card+J.card=r+3 →
    (∀ x∈M,Z x≠0) ∧ Nonempty (AnchoredDerivativeFamily M a Z 1) := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  let W := sharpCommonNumeratorWeight M J q z
  let Z := clockGridWeight W (B inputStop.val)
  intro old new fresh shape count
  change (B inputStop.val).card+J.card=r+3 at count
  have booked : (B inputStop.val).card+1+J.card=r+4 := by omega
  have pays := actual_common_all_begun_residual_flag strict ho f6 allRaw le step late line
    pure head core rel M J five sub m0 common ds qs ordinaryGuard ties pivot r1 debt old new fresh shape booked
  have weights (x : K) (xm : x∈M) : W x≠0 :=
    sharp_common_base_weight_ne_zero M J q z xm (m0 x xm) ordinaryGuard pivot
  have nz (x : K) (xm : x∈M) : Z x≠0 := by
    intro missing
    by_cases live : ∃ y∈M,Z y≠0
    · obtain ⟨y,ym,good⟩ := live
      exact anchored_linear_partial_support_exit M five model m0 Z a ym good xm missing pays
    · have all : M⊆B inputStop.val := by
        intro y ym
        by_contra outside
        exact live ⟨y,ym,(clock_grid_weight_ne_iff (B inputStop.val) (weights y ym)).mpr outside⟩
      exact actual_common_all_fixed_models_already_residual_false strict ho f6 allRaw (late.mono le)
        line pure head core rel qd M J five sub m0 model common ds qs ordinaryGuard ties pivot r1 debt
        (by change (B inputStop.val).card+J.card≤r+5; omega) all
  exact ⟨nz,anchored_grid_forward_gives_derivative_family M five m0 Z a 1 M
    (fun _ h=>h) (by omega) nz pays⟩

#print axioms actual_common_all_begun_linear_full_support
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
