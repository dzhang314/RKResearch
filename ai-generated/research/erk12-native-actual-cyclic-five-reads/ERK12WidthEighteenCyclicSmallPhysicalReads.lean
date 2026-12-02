module

public import ERK12WidthEighteenCyclicLiteralCore
public import RKSmallClockHeadSupport

@[expose] public section

/-! # Five actual physical grade-five coordinates are free in the cyclic case -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b h : Fin 18→K}

private theorem paid_head_polynomial
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (P : K[X]) (d : P.natDegree<r) :
    weightedEval (nodes A) w P∈chain (diag (nodes A)) U w r := by
  let W := chain (diag (nodes A)) U w r
  have marks := ((clock_chain_le_iff (T:=diag (nodes A)) (U:=U) (w:=w) r).mp le_rfl).2
  have term (k : ℕ) (a : K) :
      weightedEval (nodes A) w (monomial k a)=a • (diag (nodes A)^k) w := by
    funext i
    simp [mul_assoc]
  rw [P.as_sum_range' r d,map_sum]
  apply W.sum_mem
  intro k hk
  rw [term]
  exact W.smul_mem _ (marks k (Finset.mem_range.mp hk))

variable [CharZero K]

/-- A genuine fifth-grade annihilator supported on no more than
five physical coordinates vanishes in the actual cyclic chart.
Neither the visible sextic alternative nor a global count of
residual clocks is an additional assumption. -/
theorem actual_minimum_cyclic_short_fifth_annihilator_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    (ann : h∈annih (treeSpace A 5)) (short : (HeadFiber.physicalSupport h).card≤5) :
    h=0 := by
  let c := nodes A
  let a := cyclicInternalNullWeights A b
  obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
  obtain ⟨core,_⟩ := actual_minimum_cyclic_literal_core strict ho f6 nonaligned noEigen escape H
  have away (i : Fin 18) (live : h i≠0) : a i≠0 := by
    intro zero
    have ax : coordinate (K:=K) i∈ghostSpace a := axis_in_ghostSpace zero
    rw [←core] at ax
    exact live (by
      simpa only [row_coordinate] using
        mem_annih.mp ann _ (zeroSpace_le_treeSpace A 5 (H.inside ax)))
  apply HeadFiber.short_supported_clock_head_annihilator_zero (c:=c) (w:=w) ann short
  · intro P d
    have eq : weightedEval c (1:Fin 18→K) P=evalNodes A P := by
      funext i
      simp only [weightedEval_apply,Pi.one_apply,mul_one,evalNodes_apply,c]
    rw [eq]
    exact evalNodes_mem_treeSpace A P (by omega)
  · intro P deg
    apply zeroSpace_le_treeSpace A 5
    rw [H.five]
    exact paid_head_polynomial P (by have := H.lengthLower; omega)
  · intro x v hv
    rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
    obtain ⟨_,⟨p,rfl⟩,f,hf,rfl⟩ := Submodule.mem_sup.mp hv
    rw [H.five] at hf
    obtain ⟨u,hu,Q,_,e⟩ := HeadFiber.exists_poly hf
    refine ⟨∑ k : Fin 6,p k*x^k.val,Q.eval x,fun i atX nz=>?_⟩
    have pure : u∈ghostSpace a := core ▸ hu
    have zero : u i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp pure i)).resolve_left (away i nz)
    change nodes A i=x at atX
    simp only [Pi.add_apply,e,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      normTree_clockTree,weightedEval_apply,atX,zero,zero_add]
  · intro x v
    obtain ⟨u,hu,read⟩ := actual_minimum_cyclic_full_fibre strict ho f6 nonaligned noEigen escape
      (1-x) v
    refine ⟨u,hu,fun i z=>read i ?_⟩
    change nodes A i=x at z
    simp only [reflectedClock,Pi.sub_apply,Pi.one_apply,z]

/-- Every prescription on up to five specified original physical
positions is attained by a genuine grade-five numerical column.
The argument uses the full physical restriction, not a clock pool. -/
theorem actual_minimum_cyclic_five_physical_reads_onto
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (noEigen : ∀ a : K,diag (reflectedClock A) (firstSeed A b)≠a • firstSeed A b)
    (escape : ¬(back A b 1).map (diag (reflectedClock A))≤back A b 1)
    (S : Finset (Fin 18)) (small : S.card≤5) (v : Fin 18→K) :
    ∃ u∈treeSpace A 5, ∀ i∈S,u i=v i := by
  classical
  let E := treeSpace A 5
  let N : Submodule K (Fin 18→K) :=
    ⨅ i : {j : Fin 18 // j∈S}, (LinearMap.proj i.val).ker
  have nmem {z : Fin 18→K} : z∈N ↔ ∀ i∈S,z i=0 := by
    simp [N,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]
  have dual : annih (E⊔N)=⊥ := by
    apply le_antisymm _ bot_le
    intro q hq
    apply (Submodule.mem_bot K).mpr
    apply actual_minimum_cyclic_short_fifth_annihilator_zero strict ho f6 nonaligned noEigen escape
      (annih_antitone le_sup_left hq)
    apply le_trans (Finset.card_le_card _) small
    intro i hi
    by_contra! miss
    have fromN : coordinate (K:=K) i∈N := nmem.mpr (fun j hj=>by
      have ne : j≠i := fun eq=>miss (eq ▸ hj)
      simp [coordinate,ne])
    have z := mem_annih.mp hq _ ((show N≤E⊔N from le_sup_right) fromN)
    exact (HeadFiber.mem_physicalSupport i).mp hi (by simpa only [row_coordinate] using z)
  have bottom : annih (⊥ : Submodule K (Fin 18→K))=⊤ := by
    apply eq_top_iff.mpr
    intro z _
    apply mem_annih.mpr
    intro w hw
    rw [(Submodule.mem_bot K).mp hw,map_zero]
  have full : E⊔N=⊤ := by rw [←annih_annih (E⊔N),dual,bottom]
  have hmem : v∈E⊔N := by rw [full]; exact trivial
  obtain ⟨u,hu,z,hz,e⟩ := Submodule.mem_sup.mp hmem
  exact ⟨u,hu,fun i iS=>by
    simpa only [Pi.add_apply,nmem.mp hz i iS,add_zero] using congrFun e i⟩

#print axioms actual_minimum_cyclic_short_fifth_annihilator_zero
#print axioms actual_minimum_cyclic_five_physical_reads_onto

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
