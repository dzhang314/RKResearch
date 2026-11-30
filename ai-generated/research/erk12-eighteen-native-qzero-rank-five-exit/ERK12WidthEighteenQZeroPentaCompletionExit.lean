module
public import ERK12WidthEighteenPentaOpeningHead
public import ERK12WidthEighteenCoreZeroHeadDistinct
public import ERK12WidthEighteenCoreFreeCompletionPayment
public import ERK12NativeCompletionHeadInterpolation
public import ERK12NativeTwoCompletionObstruction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Physical end of the shorter rank-five proof, once the exact
measured five pairs and no other nonzero prefix label have been
identified. The interpolated input clears every opened row even
if a later model opening was not yet present at a completion. -/
theorem actual_qzero_penta_two_completions_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 5)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 6)
    (coreZero : sharpRawAnchoredBalanced A b=⊥)
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {M : Finset K} (five : M.card=5) (roots : ∀ x∈M,originalLobattoClockD x=0)
    (shape : ∀ i : Fin 18,i < cut → nodes A i∈insert (0:K) M)
    (F : SharpPentaPhysicalPairs A cut M) :
    False := by
  let mark : K → K := fun a=>w (F.opening a)
  let p := fiveCompletionInputHead M mark
  let Λ := fiveCompletionZeroClockRead M mark
  have wOpenNZ (a : K) (am : a∈M) : mark a≠0 :=
    actual_qzero_penta_opening_head_nonzero (r:=5) strict ho f6 allRaw late line head
      coreZero core Qzero F am (roots a am)
  have rootNZ (a : K) (am : a∈M) : a≠0 := by
    intro z
    have r := roots a am
    rw [z] at r
    norm_num [originalLobattoClockD] at r
  obtain ⟨a,am,z,zm,diff,_,first,second⟩ :=
    sharp_penta_first_two_pair_completions F (by omega)
  have openV (f : K[X]) (x : K) (xm : x∈M) :
      -(p f).eval x*mark x=f.eval x := by
    have e : f.eval x+(p f).eval x*mark x=0 :=
      five_completion_head_clears_model M mark f xm (wOpenNZ x xm)
    linear_combination -e
  have pay (x : K) (xm : x∈M) (f : K[X]) (fd : f.natDegree≤5)
      (clear : ∀ i : Fin 18,i < F.completion x →
        -((p f).eval (nodes A i)*w i)=f.eval (nodes A i)) :
      (primitive f).eval x=0 := by
    let c := F.completion x
    have cEarly : c < cut := F.measured x xm
    let n : Fin 18 := ⟨c.val+1,(Nat.succ_le_of_lt cEarly).trans_lt cut.isLt⟩
    have nc : n ≤ cut := Nat.succ_le_of_lt cEarly
    have cn : c < n := Nat.lt_succ_self _
    have on : F.opening x < n := (F.earlier x xm).trans cn
    have same : nodes A (F.opening x)=nodes A c := (F.openingClock x xm).trans (F.completionClock x xm).symm
    have different := actual_core_zero_distinct_same_clock_head_reads (r:=5) strict ho f6 allRaw cut late
      line head coreZero ((F.earlier x xm).trans cEarly) cEarly (ne_of_lt (F.earlier x xm)) same
    have col : weightedEval (nodes A) w (p f)∈zeroSpace A 5 :=
      actual_quintic_head_polynomial_mem pure (p f) (five_completion_head_degree M five mark f)
    apply actual_core_free_paid_completion_zero (r:=5) strict ho f6 allRaw
      (show n.val ≤ c.val+1 from le_rfl) (late.mono nc) line head coreZero f fd
      ((zeroSpace A 5).neg_mem col) _ on cn (F.openingClock x xm) (F.completionClock x xm) different
    intro i hi
    simpa only [Pi.neg_apply,weightedEval_apply] using clear i hi
  apply anchored_two_completion_constraint_impossible (rootNZ a am) (rootNZ z zm) diff.symm Λ
  · intro f fd f0 fΛ
    have p0 : (p f).eval 0=0 := fΛ
    apply pay a am f fd
    intro i hi
    have measured := hi.trans (F.measured a am)
    rcases Finset.mem_insert.mp (shape i measured) with orig|xm
    · rw [orig,p0,f0,zero_mul,neg_zero]
    · rcases F.only (nodes A i) xm i measured rfl with old|complete
      · have exactMark : w i=mark (nodes A i) := congrArg w old
        rw [exactMark,←neg_mul]
        exact openV f (nodes A i) xm
      · have too : F.completion a ≤ i := (first (nodes A i) xm).trans_eq complete.symm
        exact (not_lt_of_ge too hi).elim
  · intro f fd f0 fΛ fa
    have p0 : (p f).eval 0=0 := fΛ
    apply pay z zm f fd
    intro i hi
    have measured := hi.trans (F.measured z zm)
    rcases Finset.mem_insert.mp (shape i measured) with orig|xm
    · rw [orig,p0,f0,zero_mul,neg_zero]
    · rcases F.only (nodes A i) xm i measured rfl with old|complete
      · have exactMark : w i=mark (nodes A i) := congrArg w old
        rw [exactMark,←neg_mul]
        exact openV f (nodes A i) xm
      · by_cases isA : nodes A i=a
        · have pA : (p f).eval a=0 := by
            change (fiveCompletionInputHead M mark f).eval a=0
            rw [five_completion_head_read M mark f am,fa,neg_zero,zero_div]
          rw [isA,pA,fa,zero_mul,neg_zero]
        · have notEarly : F.completion z ≤ i := (second (nodes A i) xm isA).trans_eq complete.symm
          exact (not_lt_of_ge notEarly hi).elim

#print axioms actual_qzero_penta_two_completions_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
