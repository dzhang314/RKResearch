module
public import ERK12WidthEighteenCommonMixedMaskPaid
public import ERK12NativePaidFixedGridEvents
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The model multiplier is nonzero at each fixed clock before
the detected residual roots are factored in. -/
theorem sharp_common_base_weight_ne_zero
    (M J : Finset K) (q : K[X]) (z : K→K) {x : K}
    (xm : x∈M) (x0 : x≠0)
    (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0) :
    sharpCommonNumeratorWeight M J q z x≠0 := by
  by_cases xj : x∈J
  · rw [sharpCommonNumeratorWeight,ite_eq_left xj]
    exact div_ne_zero x0 (pivot x xj)
  · rw [sharpCommonNumeratorWeight,ite_eq_right xj]
    exact div_ne_zero x0 (ordinaryGuard x (Finset.mem_sdiff.mpr ⟨xm,xj⟩))

/-- Original one-row paid scalar flag with all still-free common
axes kept. The polynomial flag degrees are computed from the exact
residual hull at each physical prefix. This covers a residual
transition (same degree) or a first common opening (one more
output degree), without making assumptions about their placement. -/
theorem actual_common_paid_scalar_transition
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
    (f P : K[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0)
    {s t : ℕ} (Pd : P.natDegree≤s) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    let Z (n : ℕ) := clockGridWeight (sharpCommonNumeratorWeight M J q z) (B n)
    (B inputStop.val).card+s+J.card=r+4 →
    (B outputStop.val).card+t+J.card=r+5 →
    (∀ a∈M,a∉J \ O inputStop.val → f.eval a=Z inputStop.val a*P.eval a) →
    ∃ T : K[X],T.natDegree≤t ∧
      ∀ a∈M,a∉J \ O outputStop.val → (primitive f).eval a=Z outputStop.val a*T.eval a := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  let W := sharpCommonNumeratorWeight M J q z
  let Z (n : ℕ) := clockGridWeight W (B n)
  intro before after fit
  change (B inputStop.val).card+s+J.card=r+4 at before
  change (B outputStop.val).card+t+J.card=r+5 at after
  let N := finiteClockFactors (B inputStop.val)*P
  have Nd : N.natDegree+J.card≤r+4 := by
    have mulD := natDegree_mul_le (p:=finiteClockFactors (B inputStop.val)) (q:=P)
    rw [finite_clock_factors_degree] at mulD
    change N.natDegree≤(B inputStop.val).card+P.natDegree at mulD
    omega
  have van (a : K) (ab : a∈B inputStop.val) : N.eval a=0 := by
    simp only [N,eval_mul,finite_clock_factors_eval_zero _ ab,zero_mul]
  have rep (a : K) (am : a∈M) (still : a∉J \ O inputStop.val) : f.eval a=W a*N.eval a := by
    have e := fit a am still
    change f.eval a=Z inputStop.val a*P.eval a at e
    rw [e]
    simp only [Z,clockGridWeight,N,eval_mul,mul_assoc]
  obtain ⟨Q,Qd,zeros,atOut⟩ := actual_common_mixed_mask_paid_normalized_advance strict ho f6 allRaw
    le step late line pure head core rel M J five sub m0 common ds qs ordinaryGuard ties pivot
    r1 qdeg f N fd f0 Nd van rep
  obtain ⟨T,Td,deflated⟩ := finite_clock_factors_divide_paid_polynomial (B outputStop.val) Q
    (s:=t) (by omega) zeros
  refine ⟨T,Td,fun a am still=>?_⟩
  have v := atOut a am still
  change (primitive f).eval a=W a*Q.eval a at v
  rw [deflated,eval_mul,←mul_assoc] at v
  exact v

#print axioms sharp_common_base_weight_ne_zero
#print axioms actual_common_paid_scalar_transition
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
