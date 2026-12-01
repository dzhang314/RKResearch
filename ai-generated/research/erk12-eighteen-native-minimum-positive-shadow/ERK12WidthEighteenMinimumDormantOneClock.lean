module
public import ERKNativePositiveSingleShadow
public import ERK12WidthEighteenMinimumLiveHead
public import RKCert.ReviewedNative.NativeLiveCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Polynomial LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix (Fin 18) (Fin 18) K}

/-- A genuine off-core dormant receiver with nonzero clock cannot
have only zero and one other off-core predecessor clock. The core
correction is one actual membership; all other predecessor zeros
are literal, including those on the zero-weight rows. -/
theorem actual_minimum_dormant_with_one_predecessor_clock_false
    (strict : ∀ i k,i≤k→A i k=0)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w) (inside : U≤zeroSpace A 4)
    {e : Fin 18→K} (eU : e∈U) (indicator : ∀ i,e i=if live U i then 1 else 0)
    {x : Fin 18} (outside : ¬live U x) (dormant : w x=0) (nonzero : nodes A x≠0)
    (a : K) (before : ∀ i, i<x → ¬live U i → nodes A i=0∨nodes A i=a) :
    False := by
  let c := nodes A
  let P : K[X] := X*(X-C a)^2
  let u := weightedEval c e P
  let v := evalNodes A P-u
  have degree : P.natDegree≤4 := by
    change (X*(X-C a)^2).natDegree≤4
    have d := natDegree_mul_le (p:=(X:K[X])) (q:=(X-C a)^2)
    rw [natDegree_X,natDegree_pow,natDegree_X_sub_C] at d
    exact d.trans (by decide)
  have uU : u∈U := by
    have eq : u=(fun i=>P.eval (c i)*e i) := by funext i; exact weightedEval_apply c e P i
    rw [eq]
    exact clock_function_mem (fun f hf=>Head.stable (Submodule.mem_map_of_mem hf))
      (fun z=>P.eval z) eU
  have zero (i : Fin 18) (p : i.val<x.val) : v i=0 := by
    change P.eval (c i)-weightedEval c e P i=0
    rw [weightedEval_apply,indicator i]
    by_cases covered : live U i
    · rw [ite_eq_left covered,mul_one,sub_self]
    · rw [ite_eq_right covered,mul_zero,sub_zero]
      rcases before i p covered with atZero|atA
      · change c i=0 at atZero
        rw [atZero]
        simp [P]
      · change c i=a at atA
        rw [atA]
        simp [P]
  have av := causal_mat strict x v zero
  have pure : mat A v-evalNodes A (primitive P)∈zeroSpace A 5 := by
    change mat A (evalNodes A P-u)-evalNodes A (primitive P)∈zeroSpace A 5
    rw [map_sub,sub_right_comm]
    exact (zeroSpace A 5).sub_mem (primitive_defect A P degree)
      (mat_zeroSpace_charZero A 4 (inside uU))
  rw [Head.five] at pure
  obtain ⟨f,fu,Q,_,expr⟩ := HeadFiber.exists_poly pure
  have ex := congrFun expr x
  change mat A v x-(primitive P).eval (c x)=f x+weightedEval c w Q x at ex
  rw [av,val_eq_zero_of_not_live outside fu,weightedEval_apply,dormant,mul_zero,add_zero,zero_sub,neg_eq_zero] at ex
  exact (ne_of_gt (primitive_X_one_squared_factor_positive a nonzero)) ex

#print axioms actual_minimum_dormant_with_one_predecessor_clock_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
