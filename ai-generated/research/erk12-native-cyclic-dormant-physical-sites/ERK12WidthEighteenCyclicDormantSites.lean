module

public import ERK12WidthEighteenCyclicRawDichotomy

@[expose] public section

/-! # Original dormant living coordinates in the visible cyclic case -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A dormant observable is the original physical coefficient pair,
not a pooled sum at a shared clock. -/
def CyclicDormantLiving (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) (i : Fin 18) : Prop :=
  b i≠0 ∧ firstSeed A b i=0

private theorem actual_cyclic_core_off_eval
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i : Fin 18}
    (off : cyclicInternalNullWeights A b i≠0) {v : Fin 18→K} (hv : v∈U) :
    v i=0 := by
  rw [M.physicalCore] at hv
  exact (mul_eq_zero.mp (mem_ghostSpace.mp hv i)).resolve_left off

private theorem actual_cyclic_off_head_packet
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i : Fin 18}
    (off : cyclicInternalNullWeights A b i≠0) (head0 : w i=0) {n : ℕ}
    {v : Fin 18→K} (hv : v∈chain (diag (nodes A)) U w n) : v i=0 := by
  obtain ⟨u,hu,P,_,he⟩ := HeadFiber.exists_poly hv
  rw [he,Pi.add_apply,actual_cyclic_core_off_eval M off hu,weightedEval_apply,head0,mul_zero,zero_add]

private theorem actual_cyclic_dormant_head_zero
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i : Fin 18} (h : CyclicDormantLiving A b i) :
    w i=0 := by
  obtain ⟨P,_,_,eq⟩ := M.profile
  have e := congrFun eq i
  simp only [weightedEval_apply,Pi.mul_apply,h.2,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left h.1

/-- Every genuine sextic pure vector vanishes at an individual
dormant living coordinate. -/
theorem actual_cyclic_dormant_pure_sixth
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i : Fin 18} (h : CyclicDormantLiving A b i)
    {v : Fin 18→K} (hv : v∈zeroSpace A 6) : v i=0 := by
  have off : cyclicInternalNullWeights A b i≠0 :=
    fun z=>h.1 ((cyclic_internal_null_weights_zero i).mp z).2.1
  rw [M.head.six] at hv
  exact actual_cyclic_off_head_packet M off (actual_cyclic_dormant_head_zero M h) hv

/-- Two outside-core head-zero original sites cannot share their
clock, since then they agree on the entire numerical fifth space. -/
theorem actual_cyclic_off_core_head_zero_clock_injective
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i j : Fin 18}
    (offI : cyclicInternalNullWeights A b i≠0)
    (offJ : cyclicInternalNullWeights A b j≠0)
    (wi : w i=0) (wj : w j=0) (same : nodes A i=nodes A j) : i=j := by
  classical
  by_contra ne
  have sameOnFifth (v : Fin 18→K) (hv : v∈treeSpace A 5) : v i=v j := by
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
    obtain ⟨_,⟨p,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hv
    rw [M.head.five] at hf
    have fi := actual_cyclic_off_head_packet M offI wi hf
    have fj := actual_cyclic_off_head_packet M offJ wj hf
    simp only [Pi.add_apply,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      normTree_clockTree,fi,fj,add_zero,same]
  have yEq : reflectedClock A i=reflectedClock A j := by simp [reflectedClock,same]
  obtain ⟨v,hv,read⟩ := actual_minimum_cyclic_full_fibre strict ho f6 nonaligned noEigen escape
    (reflectedClock A i) (coordinate (K:=K) i)
  have e := (read i rfl).symm.trans ((sameOnFifth v hv).trans (read j yEq.symm))
  have ji : j≠i := fun h=>ne h.symm
  exact (one_ne_zero : (1:K)≠0) (by simpa [coordinate,ji] using e)

/-- A nonorigin dormant living coordinate cannot have the
same numerical clock as the actual physical origin. -/
theorem actual_cyclic_dormant_nonorigin_clock_ne_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (M : CyclicVisibleRawMask A b r U w) {i : Fin 18}
    (i0 : i≠0) (h : CyclicDormantLiving A b i) : nodes A i≠0 := by
  have off : cyclicInternalNullWeights A b i≠0 :=
    fun z=>h.1 ((cyclic_internal_null_weights_zero i).mp z).2.1
  have off0 : cyclicInternalNullWeights A b (0:Fin 18)≠0 :=
    fun z=>((cyclic_internal_null_weights_zero 0).mp z).1 rfl
  have wp : w∈zeroSpace A 5 := by
    rw [M.head.five]
    have rpos : 0<r := by have := M.head.lengthLower; omega
    have e := ((clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) r).mp le_rfl).2
      0 rpos
    simpa only [pow_zero,Module.End.one_apply] using e
  have w0 : w 0=0 := origin_zeroSpace strict 5 wp
  have c0 : nodes A 0=0 := by
    change (∑ k : Fin 18,A 0 k*1)=0
    exact Finset.sum_eq_zero (fun k _=>by rw [strict _ _ (Fin.zero_le k),zero_mul])
  intro eq
  have e := actual_cyclic_off_core_head_zero_clock_injective strict ho f6 nonaligned
    noEigen escape M off off0 (actual_cyclic_dormant_head_zero M h) w0 (eq.trans c0.symm)
  exact i0 e

#print axioms actual_cyclic_dormant_pure_sixth
#print axioms actual_cyclic_off_core_head_zero_clock_injective
#print axioms actual_cyclic_dormant_nonorigin_clock_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
