module
public import ERK12WidthEighteenSharpJointPoolsSingleClock
public import ERK12WidthEighteenAllRawFold
public import ERK12WidthEighteenVisibleExactCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A genuinely late pure direction relative to the actual clock spread,
not merely a nonzero weighted column. The latter would not suffice in
the visible-quintic chart, since the spread itself is visible. -/
def ActualSharpLateSpreadSpill (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18 → K)
    (cut : Fin 18) : Prop :=
  ∃ v ∈ zeroSpace A 6,LateAt cut.val v ∧ v ∉ sharpForwardClockSpread A

/-- The visible-quintic raw kernel does not grow at grade six.
Thus every actual retained raw tail-kernel vector is genuine quintic,
not just its projection into the numerical sextic bank. -/
theorem actual_sharp_visible_retained_kernel_quintic
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠⊥)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    {v : Fin 18→K} (kill : sharpRetainedTailProject Q cut v=0) :
    v ∈ zeroSpace A 5 := by
  have sup := ((latestClockProjection_zero_iff (sharpRetainedRawTail Q cut)
    (reflectedClock A) (quadraticSeed A b) v).mp kill).1
  have vp := actual_sharp_retained_kernel_pure strict ho f6 Q C kill
  have raw : v ∈ ghostSpace b := mem_ghostSpace.mpr (fun i=>by
    by_cases bi : b i=0
    · rw [bi,zero_mul]
    · rw [sup i (fun hi=>bi (mem_sharpRetainedRawTail.mp hi).2.2),mul_zero])
  have H : v ∈ zeroSpace A 6 ⊓ ghostSpace b := Submodule.mem_inf.mpr ⟨vp,raw⟩
  rw [actual_sharp_visible_quintic_raw_kernel_stable strict ho f6 live] at H
  exact (Submodule.mem_inf.mp H).1

/-- If the original late sextic does not escape the physical clock
spread, the retained raw tail-kernel folds genuinely. Both pools
are paid on the original matrix; the retained map preserves them.
No assumption about the order of the retained tableau is used. -/
theorem actual_sharp_visible_fold_of_no_relative_spill
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (live : (zeroSpace A 5).map (diag b) ≠⊥)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (none : ¬ActualSharpLateSpreadSpill A b cut) {v : Fin 18→K}
    (kill : sharpRetainedTailProject Q cut v=0) :
    sharpRetainedTailProject Q cut (Q.project (mat A v))=0 := by
  let u := mat A v
  let w := Q.project u
  obtain ⟨sup,bp,hp⟩ := actual_sharp_retained_kernel_paid strict ho f6 Q C kill
  have supV := ((latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) v).mp kill).1
  have vLate : LateAt cut.val v := by
    intro i before
    exact supV i (fun here=>Nat.not_lt_of_ge (mem_sharpRetainedRawTail.mp here).2.1 before)
  have uLate : LateAt cut.val u := (vLate.mat strict).mono (Nat.le_succ _)
  have uPure : u ∈ zeroSpace A 6 := mat_zeroSpace_charZero A 5
    (actual_sharp_visible_retained_kernel_quintic strict ho f6 live Q C kill)
  have uS : u ∈ sharpForwardClockSpread A := by
    by_contra escape
    exact none ⟨u,uPure,uLate,escape⟩
  have bKeep : diag b w=diag b u := Q.weight u
  have bP (x : K) : clockCharge b (reflectedClock A) u x=0 := by
    rw [←clockCharge_of_weight_product_eq bKeep x]
    exact bp x
  have hP (x : K) : clockCharge (quadraticSeed A b) (reflectedClock A) u x=0 := by
    rw [←Q.pool u x]
    exact hp x
  have uG := actual_sharp_spread_joint_pools_raw strict ho f6 uS bP hP
  have wG : w ∈ ghostSpace b := bKeep.trans uG
  apply (latestClockProjection_zero_iff
    (sharpRetainedRawTail Q cut) (reflectedClock A) (quadraticSeed A b) w).mpr
  refine ⟨fun i absent=>?_,hp⟩
  by_cases bi : b i=0
  · apply sup
    intro after
    obtain ⟨kept,later⟩ := mem_retainedAfter.mp after
    exact absent (mem_sharpRetainedRawTail.mpr ⟨kept,later.le,bi⟩)
  · exact (mul_eq_zero.mp (mem_ghostSpace.mp wG i)).resolve_left bi

#print axioms actual_sharp_visible_retained_kernel_quintic
#print axioms actual_sharp_visible_fold_of_no_relative_spill
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
