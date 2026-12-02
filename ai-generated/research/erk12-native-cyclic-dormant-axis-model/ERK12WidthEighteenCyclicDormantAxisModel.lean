module

public import ERK12WidthEighteenCyclicDormantCubicHull

@[expose] public section

/-! # Sixth-degree original coordinate model at any dormant position -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A quiet physical coordinate is a sixth numerical tree vector.
Its scalar representative evaluates to the same physical indicator at
every dormant living stage, and all its ordinary unit moments through
degree five are the original coordinate's moments, not modified weights. -/
theorem CyclicActualHeadFrame.dormant_axis_paid_model
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) {i : Fin 18} (quiet : firstSeed A b i=0) :
    ∃ P : K[X],P.natDegree≤6 ∧
      (∀ j : Fin 18,b j≠0 → firstSeed A b j=0 → P.eval (nodes A j)=coordinate (K:=K) i j) ∧
      ∀ k≤5,(primitive (X^k*P)).eval 1=b i*(nodes A i)^k := by
  have e6 := actual_minimum_cyclic_seed_null_axis strict ho f6 nonaligned noEigen escape quiet
  rw [treeSpace_coeff_sup ho (by decide : 6+1≤12)] at e6
  obtain ⟨v,hv,f,hf,fit⟩ := Submodule.mem_sup.mp e6
  obtain ⟨a,rfl⟩ := hv
  let P : K[X] := ofFn 7 a
  have pd : P.natDegree≤6 := Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤7) a)
  have pEq : evalNodes A P=coeffEval A 6 a := by
    rw [evalNodes_eq_coeffEval A P pd]
    congr 1
    exact toFn_comp_ofFn_eq_id _ _
  have e : coordinate (K:=K) i=evalNodes A P+f := fit.symm.trans (by rw [pEq])
  refine ⟨P,pd,?_,?_⟩
  · intro j live quietJ
    have ball := congrFun e j
    rw [Pi.add_apply,evalNodes_apply,M.dormant_pure_sixth live quietJ hf,add_zero] at ball
    exact ball.symm
  · intro k hk
    have p0 : probe A b k f=0 := probe_zeroSpace ho (by omega) hf
    have rowEq := congrArg (probe A b k) e
    rw [map_add,p0,add_zero,probe_evalNodes ho P k (by omega)] at rowEq
    simpa only [probe,row_coordinate,Pi.mul_apply,Pi.pow_apply] using rowEq.symm

#print axioms CyclicActualHeadFrame.dormant_axis_paid_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
