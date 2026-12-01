module
public import ERK12WidthEighteenSpreadCoprimeEventBudget
public import ERK12WidthEighteenCommonOrdinaryRead
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A paid shared-root cardinal primitive caps the actual sum of
local numerical debits. At a shared root its nonzero scalar primitive
removes one local dimension. Away from shared roots, every genuine
noncore event is a root of the deflated *anchored* numerator, including
the physical origin head event when one exists. -/
theorem actual_spread_common_primitive_local_debit
    (ho : HasOrder 12 A b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α γ : K} {Q q G R : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (M J : Finset K) (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q)
    (jRep : primitive (cardinalInput γ)=X*G)
    (reads : ∀ a : K,blockMatch (nodes A)
      ((primitive (cardinalInput γ)).eval a • (1:Fin 18→K)-R.eval a • w)
      (sharpRawAnchoredBalanced A b) a cut.val)
    (x : ClockSite (nodes A)) :
    sharpLocalNoncoreDebit A b cut x≤(if (x:K)∈J then 1 else 0)+
      (if (commonNormalizedNumerator M J q G (-R)).eval (x:K)=0 then 1 else 0)+
      (if (x:K)=0 then 1 else 0) := by
  let a := (x:K)
  let j := (primitive (cardinalInput γ)).eval a
  let G0 := sharpRawAnchoredBalanced A b
  let N := commonNormalizedNumerator M J q G (-R)
  change sharpLocalNoncoreDebit A b cut x ≤ (if a∈J then 1 else 0)+
    (if N.eval a=0 then 1 else 0)+(if a=0 then 1 else 0)
  by_cases joint : a∈J
  · let F := sharpPrefixFibreRead A cut x
    let U := G0.map F
    let V := (treeSpace A 6).map F
    let I := F 1
    let W := F w
    have sh : V ≤ (U ⊔ K∙I) ⊔ K∙W := actual_spread_prefix_local_two_read_span ho cut late line head x
    have m : j • I-R.eval a • W∈U := by
      have e := (sharp_blockMatch_iff_fibre_read cut x G0 (j • (1:Fin 18→K)-R.eval a • w)).mp (reads a)
      simpa only [map_sub,map_smul] using e
    have jnz : j≠0 := cardinal_input_primitive_nonzero γ a root ((common a).mp joint).1
    have rep : j • I=(j • I-R.eval a • W)+R.eval a • W := by abel
    have cap := two_vector_capacity_of_scalar_relation sh m jnz rep
    change sharpLocalNoncoreDebit A b cut x≤1 at cap
    rw [ite_eq_left joint]
    omega
  · have cap := actual_spread_delayed_coprime_local_event_debit ho cut late line head core rel x
      (fun _ d0 q0=>joint ((common a).mpr ⟨d0,q0⟩))
    have p : blockMatch (nodes A) (evalNodes A (X*G)+weightedEval (nodes A) w (-R))
        G0 a cut.val := by
      apply (blockMatch_read_congr (w:=j • (1:Fin 18→K)-R.eval a • w) ?_).mpr (reads a)
      intro i _ h
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
        evalNodes_apply,weightedEval_apply,eval_neg,h,←jRep,j,neg_mul]
      abel
    have z : a∈sharpCoprimeNumeratorEvents A b w Q cut → N.eval a=0 :=
      (actual_deflated_normalized_numerator_ordinary_read core late rel M J common q G (-R) ds qs joint).mp p
    have mark : (if a∈sharpCoprimeNumeratorEvents A b w Q cut then (1:ℕ) else 0) ≤
        (if N.eval a=0 then 1 else 0) := by
      by_cases seen : a∈sharpCoprimeNumeratorEvents A b w Q cut
      · rw [ite_eq_left seen,ite_eq_left (z seen)]
      · rw [ite_eq_right seen]
        exact Nat.zero_le _
    change sharpLocalNoncoreDebit A b cut x≤(if a=0 then 1 else 0)+
      (if a∈sharpCoprimeNumeratorEvents A b w Q cut then 1 else 0) at cap
    rw [ite_eq_right joint,zero_add]
    omega

#print axioms actual_spread_common_primitive_local_debit

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
