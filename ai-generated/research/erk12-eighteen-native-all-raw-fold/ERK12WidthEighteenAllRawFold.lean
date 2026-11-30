module
public import ERK12WidthEighteenAllRawQuintic
public import ERK12WidthEighteenSaturatedPaidTail

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def ActualSharpLateSpill (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) (cut : Fin 18) : Prop :=
  ∃ v ∈ zeroSpace A 6, LateAt cut.val v ∧ v∉ghostSpace b ∧
    ∀ z,clockCharge b (reflectedClock A) v z=0

theorem clockCharge_of_weight_product_eq {s : ℕ} {u v b c : Fin s→K}
    (same : diag b u=diag b v) (z : K) :
    clockCharge b c u z=clockCharge b c v z := by
  classical
  simp only [clockCharge,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases mark : c i=z
  · simpa only [clockPart,if_pos mark,diag_apply] using congrFun same i
  · simp only [clockPart,if_neg mark]

variable [CharZero K]

/-- In the all-raw quintic branch the current literal raw kernel belongs
to true F5, not merely the earlier proven membership in true F6. -/
theorem actual_sharp_all_raw_retained_kernel_quintic
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (kill : sharpRetainedTailProject Q cut v=0) :
    v∈zeroSpace A 5 := by
  obtain ⟨sup,pools⟩ := (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp kill
  have originalGrade := actual_sharp_retained_kernel_pure strict ho f6 Q atCut kill
  have g : v∈ghostSpace b := mem_ghostSpace.mpr (fun i=>by
    by_cases raw : b i=0
    · rw [raw,zero_mul]
    · rw [sup i (fun hi=>raw (mem_sharpRetainedRawTail.mp hi).2.2),mul_zero])
  exact actual_sharp_all_raw_balanced_is_quintic strict ho f6 allRaw
    (mem_sharpRawAnchoredBalanced.mpr ⟨⟨g,origin_zeroSpace strict 6 originalGrade⟩,pools⟩)

/-- If this particular cut has not exposed a true late grade-six
living spill, the next paid quotient still folds. The zero tests are
transported in the old physical clocks, not from a shortened order. -/
theorem actual_sharp_all_raw_fold_of_no_late_spill
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (atCut : SharpRetainedCut Q.kept cut)
    (none : ¬ ActualSharpLateSpill A b cut) {v : Fin 18→K}
    (kill : sharpRetainedTailProject Q cut v=0) :
    sharpRetainedTailProject Q cut (Q.project (mat A v))=0 := by
  let w := Q.project (mat A v)
  obtain ⟨sup,bPools,hPools⟩ := actual_sharp_retained_kernel_paid strict ho f6 Q atCut kill
  have supV := ((latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp kill).1
  have late : LateAt cut.val v := by
    intro j early
    exact supV j (fun jRaw=>Nat.not_lt_of_ge (mem_sharpRetainedRawTail.mp jRaw).2.1 early)
  have lateA : LateAt cut.val (mat A v) := (late.mat strict).mono (Nat.le_succ _)
  have originalPure : mat A v∈zeroSpace A 6 :=
    mat_zeroSpace_charZero A 5 (actual_sharp_all_raw_retained_kernel_quintic strict ho f6 allRaw Q atCut kill)
  have bEq : diag b w=diag b (mat A v) := Q.weight _
  have bRaw : mat A v∈ghostSpace b := by
    by_contra living
    apply none
    refine ⟨mat A v,originalPure,lateA,living,fun z=>?_⟩
    rw [←clockCharge_of_weight_product_eq bEq z]
    exact bPools z
  have wRaw : w∈ghostSpace b := bEq.trans bRaw
  apply (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) w).mpr
  refine ⟨fun i absent=>?_,hPools⟩
  by_cases living : b i=0
  · apply sup
    intro after
    obtain ⟨kept,later⟩ := mem_retainedAfter.mp after
    exact absent (mem_sharpRetainedRawTail.mpr ⟨kept,later.le,living⟩)
  · exact (mul_eq_zero.mp (mem_ghostSpace.mp wRaw i)).resolve_left living

#print axioms actual_sharp_all_raw_retained_kernel_quintic
#print axioms actual_sharp_all_raw_fold_of_no_late_spill

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
