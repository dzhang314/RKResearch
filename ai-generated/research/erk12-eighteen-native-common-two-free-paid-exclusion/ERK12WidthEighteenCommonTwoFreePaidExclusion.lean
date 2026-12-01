module
public import ERK12WidthEighteenCommonMixedMaskPaid
public import ERKNativeFiniteClockSaturatedNumerator
public import ERK12NativeTwoFreePayoutOneParameter

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A literal one-row advance from two true common free axes
to one cannot have saturated output numerator degree. The two
exact cardinals have zero input numerator, and every paid
primitive at the four other actual model labels can depend
only on the same one residual scalar. Their fixed primitive
columns are known to be independent on any four labels. -/
theorem actual_common_two_free_opening_at_saturated_degree_false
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
    (model : ∀ a∈M,originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (qdeg : q.natDegree+J.card≤r)
    {a d : K} (different : a≠d) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    a∈J \ O inputStop.val →
    d∈J \ O inputStop.val →
    J \ O outputStop.val={d} →
    (B outputStop.val).card+J.card=r+5 → False := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  let Z := sharpCommonNumeratorWeight M J q z
  intro aFree dFree outputFree full
  change (B outputStop.val).card+J.card=r+5 at full
  change J \ O outputStop.val={d} at outputFree
  have dM : d∈M := sub (Finset.mem_sdiff.mp dFree).1
  have aM : a∈M := sub (Finset.mem_sdiff.mp aFree).1
  let S := M.erase d
  have S4 : S.card=4 := by
    change (M.erase d).card=4
    rw [Finset.card_erase_of_mem dM,five]
  let V (x : K) := Z x*(finiteClockFactors (B outputStop.val)).eval x
  have columns (β : K) (inFree : β∈J \ O inputStop.val) :
      ∃ k : K,∀ x∈S,(primitive (cardinalInput β)).eval x=V x*k := by
    have rootβ := model β (sub (Finset.mem_sdiff.mp inFree).1)
    have nd : (0:K[X]).natDegree+J.card≤r+4 := by rw [natDegree_zero]; omega
    have zeros : ∀ x∈B inputStop.val,(0:K[X]).eval x=0 := fun _ _=>eval_zero
    have read (x : K) (xm : x∈M) (no : x∉J \ O inputStop.val) :
        (cardinalInput β).eval x=Z x*(0:K[X]).eval x := by
      have apart : x≠β := fun eq=>no (eq.symm ▸ inFree)
      rw [cardinal_input_other_zero β x apart rootβ (model x xm),eval_zero,mul_zero]
    obtain ⟨P,Pd,van,reads⟩ := actual_common_mixed_mask_paid_normalized_advance strict ho f6 allRaw
      le step late line pure head core rel M J five sub m0 common ds qs ordinaryGuard ties pivot
      r1 qdeg (cardinalInput β) 0 (cardinal_input_degree β) (cardinal_input_anchored β) nd zeros read
    have bound : P.natDegree≤(B outputStop.val).card := by omega
    obtain ⟨k,scalar⟩ := finite_clock_saturated_numerator_eq_scalar (B outputStop.val) P bound van
    refine ⟨k,fun x xs=>?_⟩
    obtain ⟨apart,xm⟩ := Finset.mem_erase.mp xs
    have notFree : x∉J \ O outputStop.val := by rw [outputFree,Finset.mem_singleton]; exact apart
    have v := reads x xm notFree
    change (primitive (cardinalInput β)).eval x=Z x*P.eval x at v
    rw [scalar x,←mul_assoc] at v
    exact v
  obtain ⟨h,ha⟩ := columns a aFree
  obtain ⟨k,hb⟩ := columns d dFree
  exact two_distinct_free_cardinal_payouts_not_one_parameter S S4
    (fun x hx=>model x (Finset.mem_of_mem_erase hx)) (model a aM) (model d dM)
    different V h k ha hb

#print axioms actual_common_two_free_opening_at_saturated_degree_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
