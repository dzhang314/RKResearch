module
public import ERK12WidthEighteenGradeSevenClockSpread
public import ERK12WidthEighteenDelayedModelSpill
public import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem weighted_eval_clock_advance {c w : Fin 18→K} (P : K[X]) :
    weightedEval c w (X*P)=diag c (weightedEval c w P) := by
  funext i
  simp only [weightedEval_apply,diag_apply,eval_mul,eval_X]
  ring

omit [CharZero K] in
private theorem eval_nodes_clock_advance (P : K[X]) :
    evalNodes A (X*P)=diag (nodes A) (evalNodes A P) := by
  funext i
  simp only [evalNodes_apply,diag_apply,eval_mul,eval_X]

private theorem actual_sharp_six_head_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) (allRaw : zeroSpace A 5≤ghostSpace b)
    {η : Fin 18→K} (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K} (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {v : Fin 18→K} (hv : v∈treeSpace A 6) :
    ∃ (P : K[X]),P.natDegree≤6 ∧ ∃ u∈sharpRawAnchoredBalanced A b,
      ∃ (p : K[X]),p.natDegree≤r ∧ ∃ a : K,
      v=evalNodes A P+u+weightedEval (nodes A) w p+a • η ∧
      v-evalNodes A P∈zeroSpace A 6 := by
  rw [treeSpace_coeff_sup ho (by decide : 6+1≤12)] at hv
  obtain ⟨_,⟨a,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp hv
  let P : K[X] := ofFn 7 a
  have degree : P.natDegree≤6 :=
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 0<7) a)
  have E : evalNodes A P=coeffEval A 6 a := by
    rw [evalNodes_eq_coeffEval A P degree]
    apply congrArg (coeffEval A 6)
    funext i
    exact ofFn_coeff_eq_val_of_lt a i.isLt
  have frame := hg
  rw [line,actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw,head,
    chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain] at frame
  obtain ⟨v,hv,e,he,rep⟩ := Submodule.mem_sup.mp frame
  obtain ⟨u,uU,q,qB,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨p,pD,rfl⟩ := mem_weightedBand.mp qB
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp he
  have d : p.natDegree≤r := by
    by_cases z : p=0
    · simp [z]
    · have cap := (natDegree_lt_iff_degree_lt z).mpr pD
      omega
  refine ⟨P,degree,u,uU,p,d,k,?_,?_⟩
  · rw [E,←rep]
    abel
  · rwa [E,add_sub_cancel_left]

/-- The actual grade-seven output has one more nominal degree and one
more head degree, with exactly the late line and its original clock
multiply. The returned scalar-model difference is itself genuine pure. -/
theorem actual_sharp_grade_seven_head_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=7) (allRaw : zeroSpace A 5≤ghostSpace b)
    {η : Fin 18→K} (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K} (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {v : Fin 18→K} (hv : v∈treeSpace A 7) :
    ∃ (P : K[X]),P.natDegree≤7 ∧ ∃ u∈sharpRawAnchoredBalanced A b,
      ∃ (p : K[X]),p.natDegree≤r+1 ∧ ∃ a b : K,
      v=evalNodes A P+u+weightedEval (nodes A) w p+a • η+b • diag (nodes A) η ∧
      v-evalNodes A P∈zeroSpace A 7 := by
  let C := diag (nodes A)
  rw [(actual_sharp_grade_seven_clock_spread strict ho f6).2] at hv
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨P,Pd,p,pU,t,td,a,xRep,xPure⟩ :=
    actual_sharp_six_head_model strict ho f6 allRaw line head hx
  obtain ⟨Q,Qd,q,qU,s,sd,d,yRep,yPure⟩ :=
    actual_sharp_six_head_model strict ho f6 allRaw line head hy
  have cQ : (X*Q).natDegree≤7 :=
    natDegree_mul_le_of_le (by rw [natDegree_X]) Qd
  have cs : (X*s).natDegree≤r+1 :=
    (natDegree_mul_le_of_le (by rw [natDegree_X]) sd).trans (by omega)
  let U := sharpRawAnchoredBalanced A b
  have qC : C q∈U :=
    sharp_raw_anchored_balanced_clock_invariant (Submodule.mem_map_of_mem qU)
  refine ⟨P+X*Q,natDegree_add_le_of_degree_le (Pd.trans (by decide)) cQ,p+C q,U.add_mem pU qC,
    t+X*s,natDegree_add_le_of_degree_le (td.trans (Nat.le_succ _)) cs,a,d,?_,?_⟩
  · change x+C y=(evalNodes A) (P+X*Q)+(p+C q)+weightedEval (nodes A) w (t+X*s)+a • η+d • C η
    rw [xRep,yRep]
    simp only [map_add,map_smul]
    rw [eval_nodes_clock_advance,weighted_eval_clock_advance]
    abel
  · change x+C y-evalNodes A (P+X*Q)∈zeroSpace A 7
    rw [map_add,eval_nodes_clock_advance]
    have paid := (zeroSpace A 7).add_mem (zeroSpace_mono A (by decide : 6≤7) xPure)
      (diag_zeroSpace A 6 yPure)
    rw [map_sub] at paid
    convert paid using 1
    abel

#print axioms actual_sharp_grade_seven_head_model
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
