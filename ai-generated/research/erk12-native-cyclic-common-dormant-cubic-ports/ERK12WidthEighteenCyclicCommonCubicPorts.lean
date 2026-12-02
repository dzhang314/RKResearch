module

public import ERK12WidthEighteenCyclicCommonCubic

@[expose] public section

/-! # Two forward and two backward primitives at original dormant stages -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module NativeMoments
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- These four moments refer to the first and last original nonorigin
dormant living sites, not the least and greatest numerical clocks.
The core correction is weighted zero individually and need not
belong to the fourth pure space. -/
theorem CyclicActualHeadFrame.first_last_dormant_cubic_ports
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} {P H : K[X]} (T : CyclicPaidCubicProfile A b r U w v P H) :
    ∃ x y : Fin 18, x≠0 ∧ y≠0 ∧
      (b x≠0 ∧ firstSeed A b x=0) ∧ (b y≠0 ∧ firstSeed A b y=0) ∧
      (∀ i : Fin 18, i ≠ 0 → b i ≠ 0 → firstSeed A b i = 0 → (x ≤ i ∧ i ≤ y)) ∧
      nodes A x≠0 ∧ nodes A y≠0 ∧
      (∀ k : ℕ,1≤k → k≤2 → (primitive (X^k*P)).eval (nodes A x)=0) ∧
      (∀ k : ℕ,k≤1 → (paidBackwardPolynomial (X^k*P)).eval (nodes A y)=0) := by
  classical
  have v6 : v∈zeroSpace A 6 := zeroSpace_mono A (by decide) T.quartic
  obtain ⟨a,aG,aV⟩ := M.pure_noncore_has_active_value strict v6 T.outside
  have pn : P≠0 := by intro z; exact aV (by rw [T.active a aG,z,eval_zero])
  obtain ⟨i,i0,il,ig⟩ := exists_nonorigin_dormant_of_shifted_residual_profile
    strict ho (by decide) (by decide) T.cubic T.quadratic pn
    (fun k g _=>by rw [←T.active k g,T.weighted])
  let J : Finset (Fin 18) := Finset.univ.filter (fun i=>i≠0 ∧ b i≠0 ∧ firstSeed A b i=0)
  have jIn (i : Fin 18) (i0 : i≠0) (bi : b i≠0) (gi : firstSeed A b i=0) : i∈J :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,i0,bi,gi⟩
  have nonempty : J.Nonempty := ⟨i,jIn i i0 il ig⟩
  let x := J.min' nonempty
  let y := J.max' nonempty
  obtain ⟨x0,xb,xg⟩ := (Finset.mem_filter.mp (Finset.min'_mem J nonempty)).2
  obtain ⟨y0,yb,yg⟩ := (Finset.mem_filter.mp (Finset.max'_mem J nonempty)).2
  have chron (i : Fin 18) (i0 : i≠0) (bi : b i≠0) (gi : firstSeed A b i=0) :
      x ≤ i ∧ i ≤ y :=
    ⟨Finset.min'_le J i (jIn i i0 bi gi),Finset.le_max' J i (jIn i i0 bi gi)⟩
  have xClock := M.dormant_nonorigin_clock_ne_zero strict ho f6 nonaligned noEigen escape x0 xb xg
  have yClock := M.dormant_nonorigin_clock_ne_zero strict ho f6 nonaligned noEigen escape y0 yb yg
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  let a := cyclicInternalNullWeights A b
  let D := diag (nodes A)
  let u : Fin 18→K := fun i=>if a i=0 then evalNodes A P i-v i else 0
  have uU : u∈U := by
    rw [M.physicalCore]
    apply mem_ghostSpace.mpr
    intro i
    change a i*u i=0
    by_cases z : a i=0 <;> simp [u,z]
  have uPow (k : ℕ) : (D^k) u∈U := by
    induction k with
    | zero => simpa only [pow_zero,Module.End.one_apply] using uU
    | succ k h =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact M.head.stable (Submodule.mem_map_of_mem h)
  let z (k : ℕ) := (D^k) (evalNodes A P-v)
  let s (k : ℕ) := z k-(D^k) u
  have mark (k : ℕ) : evalNodes A (X^k*P)=(D^k) (evalNodes A P) := by
    ext i
    simp only [evalNodes_apply,eval_mul,eval_pow,eval_X,D,HeadFiber.clock_power_value]
  have unedited (k : ℕ) : z k-evalNodes A (X^k*P)=-((D^k) v) := by
    rw [mark]
    simp only [z,map_sub]
    abel
  have edited (k : ℕ) : s k-evalNodes A (X^k*P)=-((D^k) v)-(D^k) u := by
    have e : s k-evalNodes A (X^k*P)=z k-evalNodes A (X^k*P)-(D^k) u := by
      dsimp [s]
      abel
    rw [e,unedited]
  have support (k : ℕ) (i : Fin 18) (i0 : i≠0)
      (notDorm : ¬(b i≠0 ∧ firstSeed A b i=0)) : s k i=0 := by
    simp only [s,z,←map_sub,D,HeadFiber.clock_power_value,Pi.sub_apply]
    by_cases ai : a i=0
    · simp [u,ai]
    · by_cases gi : firstSeed A b i=0
      · have bi : b i=0 := by by_contra live; exact notDorm ⟨live,gi⟩
        exact False.elim (ai ((cyclic_internal_null_weights_zero i).mpr ⟨i0,bi,gi⟩))
      · simp [u,ai,T.active i gi]
  have deg (k : ℕ) : (X^k*P).natDegree≤k+3 :=
    natDegree_mul_le_of_le (by rw [natDegree_X_pow]) T.cubic
  refine ⟨x,y,x0,y0,⟨xb,xg⟩,⟨yb,yg⟩,chron,xClock,yClock,?_,?_⟩
  · intro k k1 k2
    have vk : (D^k) v∈zeroSpace A 5 := by
      obtain h|h : k=1 ∨ k=2 := by omega
      · rw [h,pow_one]
        exact zeroSpace_mono A (by decide) T.nextQuartic
      · rw [h,show (2:ℕ)=1+1 by decide,pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,pow_one]
        exact T.nextQuintic
    have shape : s k-evalNodes A (X^k*P)∈zeroSpace A 5 := by
      rw [edited]
      exact (zeroSpace A 5).sub_mem ((zeroSpace A 5).neg_mem vk)
        (M.head.inside (uPow k))
    have prior (i : Fin 18) (ix : i<x) : s k i=0 := by
      by_cases i0 : i=0
      · subst i
        simp only [s,z,D,Pi.sub_apply,HeadFiber.clock_power_value,c0,zero_pow (by omega : k≠0),zero_mul,sub_zero]
      · exact support k i i0 (fun h=> (not_le_of_gt ix) (chron i i0 h.1 h.2).1)
    exact paid_causal_primitive_zero strict ((deg k).trans (by omega)) shape prior
      (fun f hf=>M.dormant_pure_sixth xb xg hf)
  · intro k k1
    have vk : (D^k) v∈zeroSpace A 4 := by
      obtain h|h : k=0 ∨ k=1 := by omega
      · rw [h,pow_zero,Module.End.one_apply]; exact T.quartic
      · rw [h,pow_one]; exact T.nextQuartic
    have shape : z k-evalNodes A (X^k*P)∈zeroSpace A 4 := by
      rw [unedited]
      exact (zeroSpace A 4).neg_mem vk
    have edit (i : Fin 18) : b i*((D^k) u) i=0 := by
      by_cases bi : b i=0
      · rw [bi,zero_mul]
      · have ai : a i≠0 :=
          fun h=>bi ((cyclic_internal_null_weights_zero i).mp h).2.1
        rw [M.core_read_zero ai (uPow k),mul_zero]
    have laterSupport (i : Fin 18) (yi : y < i) : s k i = 0 := by
      have i0 : i≠0 := fun e=> (not_lt_of_ge (Fin.zero_le y)) (e ▸ yi)
      exact support k i i0 (fun h=> (not_le_of_gt yi) (chron i i0 h.1 h.2).2)
    have columnPaid := actual_minimum_cyclic_seed_null_axis strict ho f6 nonaligned noEigen escape yg
    exact paid_backward_primitive_zero_of_edited_support strict ho (m:=4) (n:=6) (by decide)
      ((deg k).trans (by omega)) shape columnPaid yb edit laterSupport

#print axioms CyclicActualHeadFrame.first_last_dormant_cubic_ports

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
