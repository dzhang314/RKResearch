module
public import ERK12WidthEighteenMinimumLiveHead
public import ERK12WidthEighteenMinimumVisibleGradeSeven
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem minimum_tree_six_head_model
    (ho : HasOrder 12 A b) {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) {v : Fin 18→K} (hv : v∈treeSpace A 6) :
    ∃ P : K[X],P.natDegree ≤ 6 ∧ ∃ u∈U,∃ p : K[X],p.natDegree ≤ r ∧
      v=evalNodes A P+u+weightedEval (nodes A) w p ∧
      v-evalNodes A P∈zeroSpace A 6 := by
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
  obtain ⟨_,⟨a,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp hv
  let P : K[X] := ofFn 7 a
  have dP : P.natDegree ≤ 6 := Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤7) a)
  have Pread : evalNodes A P=coeffEval A 6 a := by
    rw [evalNodes_eq_coeffEval A P dP]
    apply congrArg (coeffEval A 6)
    funext i
    exact ofFn_coeff_eq_val_of_lt a i.isLt
  have head6 := hg
  rw [Head.six] at head6
  obtain ⟨u,uU,p,pd,rep⟩ := HeadFiber.exists_poly head6
  have dp : p.natDegree ≤ r := by
    by_cases z : p=0
    · simp [z]
    have h := (natDegree_lt_iff_degree_lt z).mpr pd
    omega
  refine ⟨P,dP,u,uU,p,dp,?_ ,?_⟩
  · rw [Pread,rep,add_assoc]
  · rwa [Pread,add_sub_cancel_left]

omit [CharZero K] in
private theorem minimum_eval_nodes_clock_advance (P : K[X]) :
    evalNodes A (X*P)=diag (nodes A) (evalNodes A P) := by
  funext i
  simp only [evalNodes_apply,diag_apply,eval_mul,eval_X]

omit [CharZero K] in
private theorem minimum_weighted_eval_clock_advance (w : Fin 18→K) (P : K[X]) :
    weightedEval (nodes A) w (X*P)=diag (nodes A) (weightedEval (nodes A) w P) := by
  funext i
  simp only [weightedEval_apply,diag_apply,eval_mul,eval_X]
  ring

/-- An actual E7 clock spread of the minimum E6 head has the original
nominal polynomial plus one head, one degree later. The difference
between the vector and the nominal scalar portion is genuine F7. -/
theorem minimum_tree_seven_head_model
    (ho : HasOrder 12 A b) {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w)
    (spread : treeSpace A 7=treeSpace A 6⊔(treeSpace A 6).map (diag (nodes A)))
    {v : Fin 18→K} (hv : v∈treeSpace A 7) :
    ∃ P : K[X],P.natDegree ≤ 7 ∧ ∃ u∈U,∃ p : K[X],p.natDegree ≤ r+1 ∧
      v=evalNodes A P+u+weightedEval (nodes A) w p ∧
      v-evalNodes A P∈zeroSpace A 7 := by
  let C := diag (nodes A)
  rw [spread] at hv
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨P,Pd,u,uU,p,pd,xrep,xF⟩ := minimum_tree_six_head_model ho Head hx
  obtain ⟨Q,Qd,g,gU,q,qd,yrep,yF⟩ := minimum_tree_six_head_model ho Head hy
  have cQ : (X*Q).natDegree ≤ 7 := natDegree_mul_le_of_le (by rw [natDegree_X]) Qd
  have cq : (X*q).natDegree ≤ r+1 :=
    (natDegree_mul_le_of_le (by rw [natDegree_X]) qd).trans (by omega)
  have cg : C g∈U := Head.stable (Submodule.mem_map_of_mem gU)
  refine ⟨P+X*Q,natDegree_add_le_of_degree_le (Pd.trans (by decide)) cQ,
    u+C g,U.add_mem uU cg,p+X*q,natDegree_add_le_of_degree_le (pd.trans (Nat.le_succ _)) cq,
    ?_,?_⟩
  · change x+C y=evalNodes A (P+X*Q)+(u+C g)+weightedEval (nodes A) w (p+X*q)
    rw [xrep,yrep]
    simp only [map_add]
    rw [minimum_eval_nodes_clock_advance,minimum_weighted_eval_clock_advance]
    abel
  · change x+C y-evalNodes A (P+X*Q)∈zeroSpace A 7
    rw [map_add,minimum_eval_nodes_clock_advance]
    have paid := (zeroSpace A 7).add_mem (zeroSpace_mono A (by decide : 6≤7) xF)
      (diag_zeroSpace A 6 yF)
    rw [map_sub] at paid
    convert paid using 1
    abel

#print axioms minimum_tree_seven_head_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
