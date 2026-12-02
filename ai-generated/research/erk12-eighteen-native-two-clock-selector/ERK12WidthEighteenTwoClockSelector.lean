module

public import ERK12WidthEighteenNonalignedClockFibers
public import RKCert.ReviewedNative.NativeFlatClockHead

@[expose] public section

/-! # Select either of two genuine clock-fibre numerical restrictions -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial Module RKCert.OneEscape RKCert.Endpoint

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At minimum pure sextic rank, any actual numerical grade-five read
on one clock can be retained while the entire second clock is set to
zero, without spending an extra grade. Nothing is claimed outside the
two named fibres. -/
theorem actual_minimum_grade_five_select_two_clocks
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    {x y : K} (diff : x ≠ y) {v : Fin 18 → K} (hv : v ∈ treeSpace A 5) :
    ∃ z ∈ treeSpace A 5,
      (∀ i, nodes A i = x → z i = v i) ∧ (∀ i, nodes A i = y → z i = 0) := by
  classical
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have sep := explicit_coeff_separated strict ho (q:=6) (by decide)
  have cap : finrank K (zeroSpace A (5+1)) ≤ finrank K (zeroSpace A 5)+1 := by
    change WidthPureRank A 6 ≤ WidthPureRank A 5+1
    rw [f5,f6]
  obtain ⟨r,U,w,H⟩ := flat_clock_head (j:=5) (d:=1) strict sep (by decide) (by decide) cap
  have gain := clock_invariant_outgoing (j:=5) strict
    ((PolySeparated.of_coeff sep).mono (by decide)) H.coreInside H.coreStable
  have base := H.baseRank
  change WidthPureRank A 5 = finrank K U+r at base
  change finrank K U+3 ≤ WidthPureRank A 6 at gain
  have long : 2 ≤ r := by omega
  have F5 : zeroSpace A 5 = chain (diag (nodes A)) U w r := by
    simpa only [Nat.add_zero] using H.flags 0 (by decide)
  have bank := (clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) r).mp le_rfl
  have w5 : w ∈ zeroSpace A 5 := by
    rw [F5]
    simpa only [pow_zero,one_apply_eq_self] using bank.2 0 (by omega)
  have Cw5 : diag (nodes A) w ∈ zeroSpace A 5 := by
    rw [F5]
    simpa only [pow_one] using bank.2 1 (by omega)
  have U_mask := clock_mask_invariant (fun v mv => H.coreStable (Submodule.mem_map_of_mem mv))
  have one (j : ℕ) : (1 : Fin 18 → K) ∈ treeSpace A j := by
    change Φ FiniteRootedTree.leaf A ∈ _
    exact Φ_mem_treeSpace _ _ (by simp [FiniteRootedTree.order])
  have c5 : nodes A ∈ treeSpace A 5 := by
    have h : diag (nodes A) (1 : Fin 18 → K) ∈ treeSpace A (4+1) :=
      diag_treeSpace A 4 (one 4)
    have eq : diag (nodes A) (1 : Fin 18 → K) = nodes A := by
      funext i
      simp only [diag_apply,Pi.one_apply,mul_one]
    rwa [eq] at h
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
  obtain ⟨_,⟨a,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp hv
  rw [F5] at hg
  obtain ⟨u,hu,Q,_,rfl⟩ := HeadFiber.exists_poly hg
  let α : K := ∑ j : Fin 6, a j * x^j.val
  let k : K := (x-y)⁻¹
  let m := blockMask (nodes A) x u
  let s₀ := α • (k • (nodes A-y • (1 : Fin 18 → K)))
  let s₁ := Q.eval x • (k • (diag (nodes A) w-y • w))
  have em : m ∈ zeroSpace A 5 := H.coreInside (U_mask x u hu)
  have s0 : s₀ ∈ treeSpace A 5 :=
    (treeSpace A 5).smul_mem _ ((treeSpace A 5).smul_mem _
      ((treeSpace A 5).sub_mem c5 ((treeSpace A 5).smul_mem _ (one 5))))
  have s1 : s₁ ∈ zeroSpace A 5 :=
    (zeroSpace A 5).smul_mem _ ((zeroSpace A 5).smul_mem _
      ((zeroSpace A 5).sub_mem Cw5 ((zeroSpace A 5).smul_mem _ w5)))
  refine ⟨s₀+(m+s₁),(treeSpace A 5).add_mem s0
    (zeroSpace_le_treeSpace A 5 ((zeroSpace A 5).add_mem em s1)),?_,?_⟩
  · intro i hi
    have eval : coeffEval A 5 a i = α := by
      rw [coeffEval_apply,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,smul_eq_mul,normTree_clockTree,hi]
    have kinv : k * (x-y)=1 := inv_mul_cancel₀ (sub_ne_zero.mpr diff)
    have mread : m i = u i := by simp [m,blockMask,hi]
    have scalar : s₀ i = α := by
      simp only [s₀,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,mul_one,hi,kinv]
    have head : s₁ i = Q.eval x * w i := by
      simp only [s₁,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,diag_apply,hi,
        ←sub_mul,←mul_assoc,kinv,mul_one]
    simp only [Pi.add_apply,eval,mread,scalar,head,weightedEval_apply,hi]
  · intro i hi
    simp only [s₀,s₁,m,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,
      mul_one,diag_apply,hi,sub_self,mul_zero,blockMask,ite_eq_right diff.symm,add_zero,zero_add]

#print axioms actual_minimum_grade_five_select_two_clocks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
