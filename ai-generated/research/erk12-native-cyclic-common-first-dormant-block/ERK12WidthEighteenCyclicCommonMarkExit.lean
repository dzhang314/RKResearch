module

public import ERK12WidthEighteenCyclicCommonDormant
public import RKShiftedResidualDormantIngress
public import RKCausalPrimitiveMarkBlock

@[expose] public section

/-! # The first dormant original row detects a full forward mark block -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module NativeMoments
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A cyclic pure vector outside the original quiet raw core
cannot pay an entire forward mark block of its active scalar
model. The positive clock power suppressing the origin may be
either part of the scalar model or part of the marks. This uses
only the common data of the two original raw masks. -/
theorem CyclicActualHeadFrame.first_dormant_mark_block_false
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} (v6 : v∈zeroSpace A 6) (off : v∉U)
    {t l d h : ℕ} (originMark : 0<t+l) (bound : t+l+2*d≤5)
    (coverB : 2*(t+d)+2≤12) (coverG : t+d+h+3≤12)
    {P H : K[X]} (pd : P.natDegree≤d) (hd : H.natDegree≤h)
    (fit : ∀ i,firstSeed A b i≠0 → v i=(X^t*P).eval (nodes A i))
    (profile : ∀ i,b i*v i=firstSeed A b i*H.eval (nodes A i))
    (paid : ∀ k : Fin (d+1), ((diag (nodes A))^(l+k.val)) v∈zeroSpace A 5) : False := by
  classical
  obtain ⟨active,act,nval⟩ := M.pure_noncore_has_active_value strict v6 off
  have pn : P≠0 := by intro z; exact nval (by rw [fit active act,z,mul_zero,eval_zero])
  have qd : (X^t*P).natDegree≤t+d :=
    natDegree_mul_le_of_le (by rw [natDegree_X_pow]) pd
  have qn : X^t*P≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) pn
  obtain ⟨i,i0,il,ig⟩ := exists_nonorigin_dormant_of_shifted_residual_profile
    strict ho coverB coverG qd hd qn (fun k actK _=>by rw [←fit k actK,profile])
  let J : Finset (Fin 18) := Finset.univ.filter (fun i=>i≠0 ∧ b i≠0 ∧ firstSeed A b i=0)
  have nonempty : J.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i0,il,ig⟩⟩
  let j := J.min' nonempty
  have hj : j∈J := Finset.min'_mem _ _
  obtain ⟨j0,jb,jg⟩ := (Finset.mem_filter.mp hj).2
  have liveClock := M.dormant_nonorigin_clock_ne_zero strict ho f6
    nonaligned noEigen escape j0 jb jg
  have before (i : Fin 18) (ij : i < j) (i0 : i≠0) (g0 : firstSeed A b i=0) :
      b i=0 := by
    by_contra bn
    have hi : i∈J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i0,bn,g0⟩
    exact (not_le_of_gt ij) (Finset.min'_le J i hi)
  have c0 : nodes A (0:Fin 18)=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  let a := cyclicInternalNullWeights A b
  let D := diag (nodes A)
  let u : Fin 18→K := fun i=>if a i=0 then evalNodes A (X^t*P) i-v i else 0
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
  apply pn
  refine causal_primitive_mark_block_detect (m:=5) (d:=d) (t:=t) (l:=l)
    strict liveClock (v:=v) (u:=u) pd bound ?_ ?_ ?_
  · intro k
    rw [map_add]
    exact (zeroSpace A 5).add_mem (paid k) (M.head.inside (uPow (l+k.val)))
  · intro k i ij
    simp only [HeadFiber.clock_power_value,Pi.sub_apply]
    by_cases i0 : i=0
    · subst i
      by_cases ep : l+k.val=0
      · have tp : t≠0 := by omega
        have a0 : a 0≠0 := fun e=>((cyclic_internal_null_weights_zero 0).mp e).1 rfl
        have v0 : v 0=0 := origin_zeroSpace strict 6 v6
        simp [u,a0,v0,c0,evalNodes_apply,tp]
      · simp [c0,zero_pow ep]
    · by_cases core : a i=0
      · simp [u,core]
      · by_cases residual : firstSeed A b i=0
        · exact False.elim (core ((cyclic_internal_null_weights_zero i).mpr
            ⟨i0,before i ij i0 residual,residual⟩))
        · simp [u,core,evalNodes_apply,fit i residual]
  · exact fun f hf=>M.dormant_pure_sixth jb jg hf

#print axioms CyclicActualHeadFrame.first_dormant_mark_block_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
