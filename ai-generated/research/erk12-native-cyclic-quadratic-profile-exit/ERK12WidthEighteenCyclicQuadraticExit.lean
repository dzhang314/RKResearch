module

public import ERK12WidthEighteenCyclicDormantSites
public import RKLowResidualDormantIngress
public import RKPaidPhysicalPrimitiveSite

@[expose] public section

/-! # A true off-core quadratic scalar fit contradicts the visible cyclic chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module NativeMoments
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- With a literal visible core, a genuine grade-two vector outside
the core cannot have a quadratic active scalar fit and an affine
paid residual profile. The contradiction uses exactly the first
original nonorigin dormant row and its three positive clock marks. -/
theorem actual_minimum_cyclic_off_core_quadratic_profile_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w)
    {v : Fin 18→K} (q : v∈zeroSpace A 2) (out : v∉U)
    {P H : K[X]} (pd : P.natDegree≤2) (hd : H.natDegree≤1)
    (fit : ∀ i,firstSeed A b i≠0 → v i=P.eval (nodes A i))
    (profile : ∀ i,b i*v i=firstSeed A b i*H.eval (nodes A i)) : False := by
  classical
  have nz : P≠0 := by
    intro z
    apply out
    rw [←M.fiveRaw]
    apply Submodule.mem_inf.mpr
    refine ⟨zeroSpace_mono A (by decide) q,mem_ghostSpace.mpr ?_⟩
    intro i
    by_cases active : firstSeed A b i=0
    · rw [profile i,active,zero_mul]
    · rw [fit i active,z,eval_zero,mul_zero]
  have payable (i : Fin 18) (g : firstSeed A b i≠0) :
      b i*P.eval (nodes A i)=firstSeed A b i*H.eval (nodes A i) := by
    rw [←fit i g,profile]
  obtain ⟨i,i0,il,ig⟩ := exists_nonorigin_dormant_of_low_residual_profile strict
    ho (by decide) pd hd nz payable
  let J : Finset (Fin 18) := Finset.univ.filter (fun i=>i≠0 ∧ CyclicDormantLiving A b i)
  have nonempty : J.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i0,il,ig⟩⟩
  let j := J.min' nonempty
  have hj : j∈J := Finset.min'_mem _ _
  obtain ⟨j0,jd⟩ := (Finset.mem_filter.mp hj).2
  have liveClock := actual_cyclic_dormant_nonorigin_clock_ne_zero strict ho f6
    nonaligned noEigen escape M j0 jd
  have before (i : Fin 18) (ij : i < j) (i0 : i≠0) (g0 : firstSeed A b i=0) :
      b i=0 := by
    by_contra bn
    have ki : i∈J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i0,bn,g0⟩
    exact (not_le_of_gt ij) (Finset.min'_le J i ki)
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  let a := cyclicInternalNullWeights A b
  let c := nodes A
  let D := diag c
  let u : Fin 18→K := fun i=>if a i=0 then evalNodes A P i-v i else 0
  have uU : u∈U := by
    rw [M.physicalCore]
    apply mem_ghostSpace.mpr
    intro i
    change a i*u i=0
    by_cases z : a i=0 <;> simp [u,z]
  let s := evalNodes A P-v-u
  have vPow (k : ℕ) : (D^k) v∈zeroSpace A (2+k) := by
    induction k with
    | zero => simpa only [pow_zero,Module.End.one_apply,Nat.add_zero] using q
    | succ k h =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,Nat.add_succ]
      exact diag_zeroSpace A (2+k) h
  have uPow (k : ℕ) : (D^k) u∈U := by
    induction k with
    | zero => simpa only [pow_zero,Module.End.one_apply] using uU
    | succ k h =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply]
      exact M.head.stable (Submodule.mem_map_of_mem h)
  apply nz
  apply primitive_shifted_marks_detect_at pd liveClock 1
  intro k
  let e := 1+k.val
  change (primitive (X^e*P)).eval (nodes A j)=0
  have epos : e≠0 := by dsimp [e]; omega
  have emax : e≤3 := by have := k.isLt; dsimp [e]; omega
  have degree : (X^e*P).natDegree≤5 :=
    (natDegree_mul_le_of_le (by rw [natDegree_X_pow] : (X^e:K[X]).natDegree≤e) pd).trans
      (by omega)
  have modelEq : evalNodes A (X^e*P)=(D^e) (evalNodes A P) := by
    ext i
    simp only [evalNodes_apply,eval_mul,eval_pow,eval_X,D,HeadFiber.clock_power_value,c]
  have model : (D^e) s-evalNodes A (X^e*P)∈zeroSpace A 5 := by
    have eV : (D^e) v∈zeroSpace A 5 := zeroSpace_mono A (by omega) (vPow e)
    have eU : (D^e) u∈zeroSpace A 5 := M.head.inside (uPow e)
    have split : (D^e) s-evalNodes A (X^e*P)=-((D^e) v)-(D^e) u := by
      rw [modelEq]
      simp only [s,map_sub]
      abel
    rw [split]
    exact (zeroSpace A 5).sub_mem ((zeroSpace A 5).neg_mem eV) eU
  have support (i : Fin 18) (ij : i < j) : (D^e) s i=0 := by
    rw [HeadFiber.clock_power_value]
    by_cases i0 : i=0
    · subst i
      change (nodes A 0)^e*s 0=0
      rw [c0,zero_pow epos,zero_mul]
    · by_cases core : a i=0
      · have h : s i=0 := by simp [s,u,core]
        rw [h,mul_zero]
      · by_cases residual : firstSeed A b i=0
        · exact False.elim (core ((cyclic_internal_null_weights_zero i).mpr
            ⟨i0,before i ij i0 residual,residual⟩))
        · have h : s i=0 := by simp [s,u,core,fit i residual]
          rw [h,mul_zero]
  exact paid_causal_primitive_zero strict degree model support
    (fun f hf=>actual_cyclic_dormant_pure_sixth M jd hf)

#print axioms actual_minimum_cyclic_off_core_quadratic_profile_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
