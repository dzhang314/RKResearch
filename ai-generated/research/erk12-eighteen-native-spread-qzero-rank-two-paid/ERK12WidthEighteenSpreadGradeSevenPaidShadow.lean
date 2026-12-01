module
public import ERK12WidthEighteenGradeSevenPaidShadow
public import ERK12WidthEighteenSpreadGradeSevenHeadModel
public import ERK12WidthEighteenGradeSevenScalarAlias
public import ERK12WidthEighteenActualNextPrimitive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Pay a cleared genuine grade-six input one more original row.
The only scalar freedom in the actual grade-seven representation
is the two true terminal aliases. The extra pure line and its clock
multiple vanish on the actual output prefix, without requiring
their global removal or an ordinary-order quotient. -/
theorem actual_spread_grade_seven_paid_shadow
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7)
    {cut inputStop outputStop : Fin 18} (oe : outputStop ≤ cut)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K} (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {f p : K[X]} (fd : f.natDegree ≤ 6) (pd : p.natDegree ≤ r)
    {g : Fin 18→K} (gc : g∈sharpRawAnchoredBalanced A b)
    (clear : LateAt inputStop.val (evalNodes A f+weightedEval (nodes A) w p-g)) :
    ∃ (G : K[X]) (a b₀ : K),G=primitive f+a • ((X-1)*sharpTerminalPolynomial)+
      b₀ • primitive sharpTerminalPolynomial ∧
      ∃ u∈sharpRawAnchoredBalanced A b,∃ (q : K[X]),q.natDegree≤r+1 ∧
        ∀ i : Fin 18,i < outputStop → G.eval (nodes A i)=u i+q.eval (nodes A i)*w i := by
  let c := nodes A
  let h := evalNodes A f+weightedEval c w p-g
  let v := mat A h
  have pF : weightedEval c w p∈zeroSpace A 6 := by
    apply sharpForwardClockSpread_le A
    rw [head,chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain]
    exact (show weightedBand c w (r+1)≤_ from le_sup_right) (mem_weightedBand.mpr
      ⟨p,degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le pd)),rfl⟩)
  have gF : g∈zeroSpace A 6 :=
    zeroSpace_mono A (by decide : 5≤6) (actual_sharp_raw_core_inside_quintic strict ho f6 gc)
  have left : h-evalNodes A f∈zeroSpace A 6 := by
    have psub := (zeroSpace A 6).sub_mem pF gF
    convert psub using 1
    dsimp only [h]
    abel
  have hE : h∈treeSpace A 6 := by
    have E := (treeSpace A 6).add_mem (evalNodes_mem_treeSpace A f fd)
      (zeroSpace_le_treeSpace A 6 left)
    have e : evalNodes A f+(h-evalNodes A f)=h := by abel
    rwa [e] at E
  have vE : v∈treeSpace A 7 := mat_treeSpace A 6 hE
  have vl : LateAt outputStop.val v := (clear.mat strict).mono step
  obtain ⟨G,degree,u,uc,q,qd,a,d,rep,pure⟩ :=
    actual_spread_grade_seven_head_model strict ho f6 line head vE
  have advance : v-evalNodes A (primitive f)∈zeroSpace A 7 := by
    have inF : mat A (h-evalNodes A f)∈zeroSpace A 7 := mat_zeroSpace_charZero A 6 left
    rw [map_sub] at inF
    have ad := (zeroSpace A 7).add_mem inF (primitive_defect A f fd)
    convert ad using 1
    dsimp only [v]
    abel
  have paidAlias : evalNodes A (G-primitive f)∈zeroSpace A 7 := by
    rw [map_sub]
    convert (zeroSpace A 7).sub_mem advance pure using 1
    abel
  obtain ⟨a₀,b₀,eq⟩ := actual_sharp_grade_seven_scalar_alias strict ho f6
    ((natDegree_sub_le _ _).trans (max_le degree (primitive_natDegree_le fd))) paidAlias
  refine ⟨G,a₀,b₀,?_, -u,(sharpRawAnchoredBalanced A b).neg_mem uc,-q,by rwa [natDegree_neg],?_⟩
  · have e : G=primitive f+(G-primitive f) := by abel
    rw [eq,←add_assoc] at e
    exact e
  · intro i early
    have stop : i < cut := early.trans_le oe
    have e := congrFun rep i
    change v i= (evalNodes A G) i+u i+(weightedEval c w q) i+
      (a • η) i+(d • diag c η) i at e
    simp only [vl i early,evalNodes_apply,weightedEval_apply,Pi.smul_apply,smul_eq_mul,
      diag_apply,late i stop,mul_zero,add_zero] at e
    simp only [Pi.neg_apply,eval_neg]
    linear_combination -e

#print axioms actual_spread_grade_seven_paid_shadow
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
