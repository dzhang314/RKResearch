module
public import ERK12WidthEighteenCommonMixedMaskInput
public import ERK12WidthEighteenMixedPrefixMaskPayment
public import ERK12NativeCommonPrimitiveNumeratorDegree
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Native original one-row paid primitive with a genuinely
shared-deflated numerator. Input room assigns all open or
completed fixed reads and allows the unseen common scalars
freely. Output increments the true polynomial budget by one
and uses only the newly measured original prefix. -/
theorem actual_common_mixed_mask_paid_normalized_advance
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
    (r1 : 1≤r) (qdeg : q.natDegree+J.card≤r)
    (f N : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (nd : N.natDegree+J.card≤r+4) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    let Z := sharpCommonNumeratorWeight M J q z
    (∀ a∈B inputStop.val,N.eval a=0) →
    (∀ a∈M,a∉J \ O inputStop.val → f.eval a=Z a*N.eval a) →
    ∃ P : K[X], P.natDegree+J.card≤r+5 ∧
      (∀ a∈B outputStop.val,P.eval a=0) ∧
      ∀ a∈M,a∉J \ O outputStop.val → (primitive f).eval a=Z a*P.eval a := by
  dsimp only
  intro zeros reads
  obtain ⟨p,pd,matchOld⟩ := actual_common_mixed_mask_realize_anchored_input (late.mono le)
    core rel M J five sub m0 common ds qs ordinaryGuard ties pivot r1 qdeg f N fd f0 nd zeros reads
  obtain ⟨v,vU,R,RD,trace⟩ := actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw step
    late line pure head f p fd pd matchOld
  have rd : R.natDegree≤r := by
    by_cases rz : R=0
    · simp [rz]
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt rz).mpr RD)
  obtain ⟨G,Gd,rep⟩ := primitive_factor_of_anchored_quintic f fd f0
  have actual (a : K) : blockMatch (nodes A) (evalNodes A ((X:K[X])*G)+weightedEval (nodes A) w (-R))
      (sharpRawAnchoredBalanced A b) a outputStop.val := by
    refine ⟨v,vU,fun i early _=>?_⟩
    have e := trace i early
    rw [rep] at e
    simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply,eval_neg]
    linear_combination -e
  have p := (actual_common_mixed_mask_iff_normalized_hull_and_fixed_reads (F:=G) (p:=-R)
    late core rel M J sub m0 common ds qs ordinaryGuard ties pivot).mp actual
  refine ⟨commonNormalizedNumerator M J q G (-R),
    common_primitive_numerator_degree M J five sub q G R qdeg Gd rd,p.1,?_⟩
  rw [rep]
  exact p.2

#print axioms actual_common_mixed_mask_paid_normalized_advance
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
