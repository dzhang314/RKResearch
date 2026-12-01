module
public import ERK12WidthEighteenCommonOneFreeResidualFlag
public import ERK12WidthEighteenCommonFreeResidualForeign
public import ERK12NativeOneFreeConstantShiftExit
public import ERK12NativeOneFreeLinearShiftExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A physically budgeted constant or affine residual shift
cannot leave the same single true common root free at both cuts.
All nonfree support is proved from the exact original paid rules. -/
theorem actual_common_one_free_small_residual_false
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
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) {a γ : K} {s : ℕ} (small : s≤1) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    let Z := clockGridWeight (sharpCommonNumeratorWeight M J q z) (B inputStop.val)
    J \ O inputStop.val={γ} → J \ O outputStop.val={γ} →
    a∉B inputStop.val → B outputStop.val=insert a (B inputStop.val) →
    (B inputStop.val).card+s+J.card=r+4 →
    False := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  let W := sharpCommonNumeratorWeight M J q z
  let Z := clockGridWeight W (B inputStop.val)
  intro before after fresh shape budget
  change J \ O inputStop.val={γ} at before
  have free : γ∈J \ O inputStop.val := by rw [before]; exact Finset.mem_singleton_self _
  obtain ⟨γJ,γold⟩ := Finset.mem_sdiff.mp free
  have clear : blockMatch c w U γ inputStop.val :=
    not_not.mp (fun bad=>γold (mem_common_opening_event.mpr ⟨γJ,bad⟩))
  have ob := actual_common_free_residual_events_are_foreign strict ho f6 allRaw
    (late.mono le) line pure head core rel qd J common ties γJ clear
  have live (x : K) (xm : x∈M) : Z x≠0 := by
    have w0 : W x≠0 := sharp_common_base_weight_ne_zero M J q z xm (m0 x xm) ordinaryGuard pivot
    exact (clock_grid_weight_ne_iff (B inputStop.val) w0).mpr
      (fun seen=>ob x seen (model x xm))
  have advance := actual_common_one_free_residual_flag strict ho f6 allRaw le step late line
    pure head core rel M J five sub m0 common ds qs ordinaryGuard ties pivot r1 debt
    before after fresh shape budget
  by_cases zero : s=0
  · subst s
    exact fixed_one_free_constant_forward_shift_false M five model m0 (sub γJ) Z
      (fun x xm _=>live x xm) advance
  have one : s=1 := by omega
  subst s
  let modified (x : K) := if x=γ then 0 else Z x
  have atγ : modified γ=0 := by simp [modified]
  have outside (x : K) (xγ : x≠γ) : modified x=Z x := by
    change (if x=γ then 0 else Z x)=Z x
    exact ite_eq_right xγ
  apply fixed_one_free_linear_forward_shift_false M five model (sub γJ) (a:=a) modified atγ
    (fun x xm xγ=>by rw [outside x xγ]; exact live x xm)
  intro f P fd f0 Pd raw
  obtain ⟨R,Rd,reads⟩ := advance f P fd f0 Pd (fun x xm xγ=>by simpa only [outside x xγ] using raw x xm xγ)
  exact ⟨R,Rd,fun x xm xγ=>by simpa only [outside x xγ] using reads x xm xγ⟩

#print axioms actual_common_one_free_small_residual_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
