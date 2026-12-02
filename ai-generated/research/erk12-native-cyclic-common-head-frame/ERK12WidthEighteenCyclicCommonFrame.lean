module

public import ERK12WidthEighteenCyclicRawDichotomy

@[expose] public section

/-! # The same measured cyclic head and dormant sites in both raw masks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open RKCert.Endpoint.WeightedClock
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The common data of the true cyclic raw-mask branches. The head
profile is allowed to be zero, so the wholly raw arm is included. -/
structure CyclicActualHeadFrame (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (r : ℕ) (U : Submodule K (Fin 18→K)) (w : Fin 18→K) : Prop where
  head : MinimumLiveHead A r U w
  physicalCore : U=ghostSpace (cyclicInternalNullWeights A b)
  profile : ∃ P : K[X], P.natDegree≤finrank K U ∧
    weightedEval (reflectedClock A) (firstSeed A b) P=b*w

theorem CyclicVisibleRawMask.commonFrame
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) : CyclicActualHeadFrame A b r U w := by
  obtain ⟨P,_,degree,pay⟩ := M.profile
  exact ⟨M.head,M.physicalCore,⟨P,degree,pay⟩⟩

theorem CyclicActualHeadFrame.head_mem_fifth
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) : w∈zeroSpace A 5 := by
  rw [M.head.five]
  have pos : 0<r := by have := M.head.lengthLower; omega
  have e := ((clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) r).mp le_rfl).2 0 pos
  simpa only [pow_zero,Module.End.one_apply] using e

theorem CyclicActualHeadFrame.dormant_head_zero
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) {i : Fin 18}
    (bi : b i≠0) (gi : firstSeed A b i=0) : w i=0 := by
  obtain ⟨P,_,e⟩ := M.profile
  have read := congrFun e i
  simp only [weightedEval_apply,Pi.mul_apply,gi,mul_zero] at read
  exact (mul_eq_zero.mp read.symm).resolve_left bi

theorem CyclicActualHeadFrame.dormant_pure_sixth
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w) {i : Fin 18}
    (bi : b i≠0) (gi : firstSeed A b i=0)
    {v : Fin 18→K} (v6 : v∈zeroSpace A 6) : v i=0 := by
  rw [M.head.six] at v6
  obtain ⟨u,hu,P,_,fit⟩ := HeadFiber.exists_poly v6
  have ai : cyclicInternalNullWeights A b i≠0 :=
    fun e=>bi ((cyclic_internal_null_weights_zero i).mp e).2.1
  have u0 : u i=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (M.physicalCore ▸ hu) i)).resolve_left ai
  rw [fit,Pi.add_apply,weightedEval_apply,u0,M.dormant_head_zero bi gi,mul_zero,zero_add]

/-- A non-core pure vector must have a nonzero coordinate seen by
the actual first residual. This uses physical support, not the
visible-stable intersection of the full weight kernel with F5. -/
theorem CyclicActualHeadFrame.pure_noncore_has_active_value
    (strict : ∀ i j,i≤j → A i j=0)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicActualHeadFrame A b r U w)
    {v : Fin 18→K} (v6 : v∈zeroSpace A 6) (outside : v∉U) :
    ∃ i,firstSeed A b i≠0 ∧ v i≠0 := by
  classical
  by_contra! absent
  apply outside
  rw [M.physicalCore]
  apply mem_ghostSpace.mpr
  intro i
  by_cases a0 : cyclicInternalNullWeights A b i=0
  · rw [a0,zero_mul]
  · have v0 : v i=0 := by
      by_cases i0 : i=0
      · subst i
        exact origin_zeroSpace strict 6 v6
      · by_cases g0 : firstSeed A b i=0
        · have bi : b i≠0 := fun e=>a0 ((cyclic_internal_null_weights_zero i).mpr ⟨i0,e,g0⟩)
          exact M.dormant_pure_sixth bi g0 v6
        · exact absent i g0
    rw [v0,mul_zero]

variable [CharZero K]

/-- Both actual cyclic raw masks furnish the same measured head
profile and original literal core, without a visibility assumption. -/
theorem actual_minimum_cyclic_common_head_frame
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1) :
    ∃ r U w,CyclicActualHeadFrame A b r U w := by
  rcases actual_minimum_cyclic_raw_mask_dichotomy strict ho f6 nonaligned noEigen escape with raw|visible
  · obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
    obtain ⟨physical,_⟩ := actual_minimum_cyclic_literal_core strict ho f6 nonaligned noEigen escape H
    have w5 : w∈zeroSpace A 5 := by
      rw [H.five]
      have pos : 0<r := by have := H.lengthLower; omega
      have e := ((clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) r).mp le_rfl).2 0 pos
      simpa only [pow_zero,Module.End.one_apply] using e
    have wz : b*w=0 := LinearMap.mem_ker.mp (raw (zeroSpace_mono A (by decide) w5))
    exact ⟨r,U,w,⟨H,physical,⟨0,by simp,by rw [map_zero,wz]⟩⟩⟩
  · obtain ⟨r,U,w,M⟩ := visible
    exact ⟨r,U,w,M.commonFrame⟩

#print axioms CyclicActualHeadFrame.dormant_pure_sixth
#print axioms CyclicActualHeadFrame.pure_noncore_has_active_value
#print axioms actual_minimum_cyclic_common_head_frame

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
