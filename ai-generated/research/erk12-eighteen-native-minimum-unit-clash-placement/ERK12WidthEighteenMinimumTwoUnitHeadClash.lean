module
public import ERK12WidthEighteenMinimumThreeMaskPlacement
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- Two actual exterior unit heads with different amplitudes
cannot both have only zero and unit exterior predecessors.
The true core-masked quadratic has two distinct unit receiver
reads but a single shared affine correction. -/
theorem actual_minimum_unit_head_clash
    (strict : ∀ i k,i≤k→A i k=0)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (bank : MinimumThreeMaskBank A U)
    {i j : Fin 18} (ci : nodes A i=1) (cj : nodes A j=1)
    (oi : ¬live U i) (oj : ¬live U j) (diff : w i≠w j)
    (prev_i : ∀ k < i,¬live U k→nodes A k=0∨nodes A k=1)
    (prev_j : ∀ k < j,¬live U k→nodes A k=0∨nodes A k=1) :
    False := by
  let c := nodes A
  let P : K[X] := X*(X-1)
  let u := weightedEval c bank.indicator P
  let v := evalNodes A P-u
  have degree : P.natDegree≤4 := by
    have d := natDegree_mul_le (p:=(X:K[X])) (q:=(X-C 1))
    rw [natDegree_X,natDegree_X_sub_C] at d
    exact d.trans (by decide)
  have uU : u∈U := by
    have eq : u=(fun i=>P.eval (c i)*bank.indicator i) := by
      funext i
      exact weightedEval_apply c bank.indicator P i
    rw [eq]
    exact clock_function_mem (fun f hf=>Head.stable (Submodule.mem_map_of_mem hf))
      (fun z=>P.eval z) bank.indicatorMem
  have readZero (k : Fin 18) (cover : ¬live U k→c k=0∨c k=1) : v k=0 := by
    change P.eval (c k)-weightedEval c bank.indicator P k=0
    rw [weightedEval_apply,bank.indicatorExact]
    by_cases here : live U k
    · rw [ite_eq_left here,mul_one,sub_self]
    · rw [ite_eq_right here,mul_zero,sub_zero]
      rcases cover here with z|o
      · rw [z]; simp [P]
      · rw [o]; simp [P]
  have vi : mat A v i=0 := causal_mat strict i v (fun k lt=>readZero k (prev_i k lt))
  have vj : mat A v j=0 := causal_mat strict j v (fun k lt=>readZero k (prev_j k lt))
  have pure : mat A v-evalNodes A (primitive P)∈zeroSpace A 5 := by
    change mat A (evalNodes A P-u)-evalNodes A (primitive P)∈zeroSpace A 5
    rw [map_sub,sub_right_comm]
    exact (zeroSpace A 5).sub_mem (primitive_defect A P degree)
      (mat_zeroSpace_charZero A 4 (inside uU))
  rw [Head.five] at pure
  obtain ⟨f,fU,N,_,read⟩ := HeadFiber.exists_poly pure
  have e := congrFun read i
  have d := congrFun read j
  change mat A v i-(primitive P).eval (nodes A i)=f i+weightedEval c w N i at e
  change mat A v j-(primitive P).eval (nodes A j)=f j+weightedEval c w N j at d
  have ci' : c i=1 := ci
  have cj' : c j=1 := cj
  rw [vi,ci,zero_sub,val_eq_zero_of_not_live oi fU,zero_add,weightedEval_apply,ci'] at e
  rw [vj,cj,zero_sub,val_eq_zero_of_not_live oj fU,zero_add,weightedEval_apply,cj'] at d
  have bit : N.eval 1=0 := by
    have prod : N.eval 1*(w i-w j)=0 := by rw [mul_sub,←e,←d,sub_self]
    exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr diff)
  rw [bit,zero_mul,neg_eq_zero] at e
  have pp : P=monomial 2 (1:K)-monomial 1 1 := by
    change X*(X-1)=_
    rw [mul_sub,mul_one]
    have a : monomial 1 (1:K)=X := monomial_one_one_eq_X
    have d : monomial 2 (1:K)=X*X := by rw [←X_pow_eq_monomial,pow_two]
    rw [a,d]
  rw [pp,map_sub,primitive_monomial,primitive_monomial,eval_sub,eval_monomial,eval_monomial] at e
  norm_num at e

#print axioms actual_minimum_unit_head_clash

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
