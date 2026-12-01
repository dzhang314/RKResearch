module
public import ERK12NativeCommonCardinalDeflation
public import ERK12WidthEighteenNonzeroQLocalRead
public import ERK12WidthEighteenMixedPrefixMaskPayment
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

/-- The true localized cardinal/head input clears each original
strict-prefix fibre outside its own common model clock. This
argument uses the unnormalized literal relation, including poles. -/
theorem actual_common_cardinal_matches_off_clock
    {cut : Fin 18} {g w η : Fin 18 → K} {α γ : K} {Q p : K[X]}
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (root : originalLobattoClockD γ=0)
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    {a : K} (apart : a≠γ) :
    blockMatch (nodes A) (evalNodes A (cardinalInput γ)+weightedEval (nodes A) w p)
      (sharpRawAnchoredBalanced A b) a cut.val := by
  let e := evalNodes A (cardinalInput γ)+weightedEval (nodes A) w p
  let v := (a*originalLobattoClockD a) • (1:Fin 18→K)-Q.eval a • w
  have m : blockMatch (nodes A) v (sharpRawAnchoredBalanced A b) a cut.val :=
    actual_delayed_original_block_relation core late rel a
  have fEval := congrArg (fun F : K[X]=>F.eval a) (cardinal_input_original_deflation γ root)
  have pEval := congrArg (fun F : K[X]=>F.eval a) deflated
  change (((X:K[X])-C γ)*cardinalInput γ).eval a=(C ((132:K)^3)*X*originalLobattoPolynomial).eval a
    at fEval
  change (((X:K[X])-C γ)*p).eval a=(-(C ((132:K)^3)*Q)).eval a at pEval
  simp only [eval_mul,eval_sub,eval_X,eval_C,original_lobatto_poly_eval] at fEval
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_neg] at pEval
  apply (blockMatch_nonzero_smul_read (sub_ne_zero.mpr apart)).mp
  apply (blockMatch_read_congr (w:=((132:K)^3) • v) ?_).mpr (blockMatch_smul_read _ m)
  intro i _ atA
  simp only [e,v,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,
    evalNodes_apply,weightedEval_apply,atA]
  calc
    _ = (a-γ)*(cardinalInput γ).eval a+((a-γ)*p.eval a)*w i := by ring
    _ = _ := by rw [fEval,pEval]; ring

/-- A localized common cardinal pays exactly its own primitive
from the original HasOrder at the next measured stage. The
only remaining input condition is the physical read on the
chosen common block, not a projected cancellation. -/
theorem actual_common_cardinal_paid_read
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
    {g : Fin 18 → K} {α γ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (atCommon : blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ inputStop.val) :
    ∃ R : K[X],R.degree<((r+1:ℕ):WithBot ℕ) ∧ ∀ a : K,
      blockMatch (nodes A) ((primitive (cardinalInput γ)).eval a • (1:Fin 18→K)-R.eval a • w)
        (sharpRawAnchoredBalanced A b) a outputStop.val := by
  have part (a : K) : blockMatch (nodes A)
      (evalNodes A (cardinalInput γ)+weightedEval (nodes A) w p)
      (sharpRawAnchoredBalanced A b) a inputStop.val := by
    by_cases apart : a=γ
    · subst a
      apply (blockMatch_read_congr ?_).mpr atCommon
      intro i _ atγ
      simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,evalNodes_apply,
        weightedEval_apply,atγ]
    · exact actual_common_cardinal_matches_off_clock core (late.mono le) rel root deflated apart
  obtain ⟨v,vu,R,Rd,trace⟩ := actual_all_raw_mixed_prefix_mask_payment strict ho f6 allRaw
    step late line pure head (cardinalInput γ) p (cardinal_input_degree γ) pd part
  refine ⟨R,Rd,fun a=>⟨v,vu,fun i early atA=>?_⟩⟩
  have h := trace i early
  rw [atA] at h
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  linear_combination -h

#print axioms actual_common_cardinal_matches_off_clock
#print axioms actual_common_cardinal_paid_read
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
