module

public import ERK12WidthEighteenEigenLiteralFrame
public import ERKLiteralTerminalReflectedRows
public import ERKUnaryDefectParallelFloor

@[expose] public section

/-! # Exact paid projected reflected rows and the live final retained site -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- All lower genuine original-grade inputs transfer equally under
literal restriction and exact readback, without a new order claim. -/
theorem eigen_literal_copy_grade_iff
    (strict : ∀ i j,i≤j → A i j=0) {x : Fin 17} (frame : EigenLiteralFrame A b x)
    {g : ℕ} (grade : g≤10) (u : Fin 17→K) :
    u∈treeSpace (prefixMatrix A (Nat.le_succ 17)) g ↔ literalTerminalCopy x u∈treeSpace A g := by
  rw [strict_prefix_treeSpace_eq_image strict]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [literalTerminalCopy_restrict x v (frame.exactRead _ (treeSpace_mono A grade hv))]
    exact hv
  · intro h
    exact ⟨_,h,prefix_restrict_literalTerminalCopy x u⟩

theorem eigen_literal_grade_rank
    (strict : ∀ i j,i≤j → A i j=0) {x : Fin 17} (frame : EigenLiteralFrame A b x)
    {g : ℕ} (grade : g≤10) :
    finrank K (treeSpace (prefixMatrix A (Nat.le_succ 17)) g)=finrank K (treeSpace A g) := by
  rw [strict_prefix_treeSpace_eq_image strict]
  exact finrank_image_of_exact_readback _ _ (literalTerminalCopy x)
    (fun v hv=>literalTerminalCopy_restrict x _ (frame.exactRead _ (treeSpace_mono A grade hv)))

/-- There is a genuine order-twelve unary gap on the retained literal
prefix, not ordinary order twelve. Its exact first reflected row is
minus the original terminal weight times the measured discrepancy.
Ordinary width-seventeen order-twelve exclusion forces the new last
weight, its reflected clock, and its discrepancy to be nonzero. -/
theorem actual_eigen_literal_first_and_last
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {x : Fin 17} (frame : EigenLiteralFrame A b x) :
    let B := prefixMatrix A (Nat.le_succ 17)
    let w := literalTerminalFold x b
    let η := literalTerminalDiscrepancy A x
    let j := Fin.last 16
    firstSeed B w=(-b (Fin.last 17)) • η ∧
      w j≠0 ∧ reflectedClock B j≠0 ∧ η j≠0 ∧ b (Fin.last 17)*η j=w j*reflectedClock B j := by
  let B := prefixMatrix A (Nat.le_succ 17)
  let w := literalTerminalFold x b
  let η := literalTerminalDiscrepancy A x
  let S := literalTerminalCopy (K:=K) x
  let t := Fin.last 17
  let j := Fin.last 16
  have fr : firstSeed B w=(-b t) • η := by
    funext i
    let u := coordinate (K:=K) i
    have e := literalTerminalFold_reflected_row_difference strict x b frame.sameClock 0 u
    change row (firstSeed A b) (S u)-row (firstSeed B w) u=
      ((0+1:ℕ):K)*reflectedStageWeight A b 0 t*row η u at e
    have paid : row (firstSeed A b) (S u)=0 := by
      rw [frame.exactResidual,show S u t=u x from literalTerminalCopy_tail_apply x u,
        show S u x.castSucc=u x from literalTerminalCopy_prefix_apply x u x,sub_self,mul_zero]
    rw [paid,show row (firstSeed B w) u=firstSeed B w i from row_coordinate _ _,
      show row η u=η i from row_coordinate _ _] at e
    simp only [Nat.zero_add,Nat.cast_one,one_mul,reflectedStageWeight,pow_zero,mul_one] at e
    change firstSeed B w i=(-b t)*η i
    linear_combination -e
  have floor (D : Matrix (Fin 17) (Fin 17) K) (z : Fin 17→K)
      (st : ∀ i j,i≤j → D i j=0) (p : HasOrder 12 D z) : False :=
    (by decide : ¬18≤17) (p.erk_order_twelve_stages_field st)
  have lastData := strict_unary_gap_final_data (p:=12) (n:=16) floor
    (prefix_strict_lower strict (Nat.le_succ 17)) (by decide) frame.orderEleven frame.onlyUnary
    frame.prevKernel (actual_width_eighteen_last_physical_weight_ne_zero strict ho) fr
  exact ⟨fr,lastData⟩

/-- The first two additional physical reflected functionals are paid
at their actual original grades despite the one unary fold error. -/
theorem actual_eigen_literal_reflected_annih
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {x : Fin 17} (frame : EigenLiteralFrame A b x) {g k : ℕ}
    (before : g≤9) (budget : g+k+2≤12) :
    reflectedStageRow (prefixMatrix A (Nat.le_succ 17)) (literalTerminalFold x b) k∈
      annih (treeSpace (prefixMatrix A (Nat.le_succ 17)) g) := by
  apply mem_annih.mpr
  intro u hu
  have p := (eigen_literal_copy_grade_iff strict frame (before.trans (by decide : 9≤10)) u).mp hu
  have v := mem_annih.mp (reflectedStageRow_annih ho g k budget) _ p
  have h := mem_annih.mp frame.prevKernel _ (treeSpace_mono _ before hu)
  have e := literalTerminalFold_reflected_row_difference strict x b frame.sameClock k u
  simpa only [v,h,mul_zero,zero_sub,neg_eq_zero] using e

#print axioms eigen_literal_copy_grade_iff
#print axioms eigen_literal_grade_rank
#print axioms actual_eigen_literal_first_and_last
#print axioms actual_eigen_literal_reflected_annih

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
