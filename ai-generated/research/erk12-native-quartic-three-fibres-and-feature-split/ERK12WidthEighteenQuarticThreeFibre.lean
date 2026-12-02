module

public import ERK12WidthEighteenNonalignedClockFibers
public import ERK12WidthEighteenMinimumLiveHead

@[expose] public section

/-! # At most one new quintic direction on a fixed clock at quartic rank three -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch RKCert.OneEscape Reverse Module

noncomputable section
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

private theorem exists_add_smul_of_rank_gap {P Q : Submodule K V} (inc : P≤Q)
    (cap : finrank K Q≤finrank K P+1) :
    ∃ w∈Q, ∀ v∈Q, ∃ u∈P, ∃ a : K, v=u+a • w := by
  classical
  by_cases h : Q≤P
  · exact ⟨0,Q.zero_mem,fun v hv=>⟨v,h hv,0,by simp⟩⟩
  · change ¬(∀ ⦃v⦄, v∈Q → v∈P) at h
    have pick : ∃ w∈Q, w∉P := by
      by_contra! neg
      exact h (fun v hv=>neg v hv)
    obtain ⟨w,wQ,wP⟩ := pick
    have j : P⊔(K ∙ w)≤Q := sup_le inc ((Submodule.span_singleton_le_iff_mem w Q).mpr wQ)
    have r := Submodule.finrank_sup_span_singleton wP
    have eq : P⊔(K ∙ w)=Q :=
      Submodule.eq_of_le_of_finrank_le j (by simpa only [r] using cap)
    refine ⟨w,wQ,fun v hv=>?_⟩
    rw [←eq] at hv
    obtain ⟨u,hu,d,hd,e⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hd
    exact ⟨u,hu,a,e.symm⟩

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A single genuine quintic column, chosen once for the tableau, suffices
in addition to the quartic space when reading the full pure quintic room
on any one clock. The lower lift and scalar may depend on that clock. -/
theorem actual_quartic_three_pure_quintic_fibre_affine
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=3) (f6 : WidthPureRank A 6=6) :
    ∃ w∈zeroSpace A 5, ∀ x : K, ∀ v∈zeroSpace A 5,
      ∃ u∈zeroSpace A 4, ∃ a : K, ∀ i, nodes A i=x → v i=u i+a*w i := by
  let P := zeroSpace A 4
  let Q := zeroSpace A 5
  let C := diag (nodes A)
  have sub : P≤Q := zeroSpace_mono A (by decide)
  have rP : finrank K P=3 := f4
  have rQ : finrank K Q=5 := actual_width18_quintic_pure_rank_five strict ho
  by_cases stable : P.map C≤P
  · obtain ⟨r,U,w,H⟩ := actual_minimum_live_head strict ho f6
    have pu : P≤U := H.maximal P stable sub
    have h := Submodule.finrank_mono pu
    have rU : finrank K U=3 := by
      have a := H.rank
      have d := H.lengthLower
      omega
    have len : r=2 := by have a := H.rank; omega
    have up : U=P := (Submodule.eq_of_le_of_finrank_le pu (by rw [rP,rU])).symm
    have oneW : (1 : Module.End K (Fin 18 → K)) w=w := rfl
    have split : Q=(P⊔(K ∙ w))⊔(K ∙ C w) := by
      simpa only [Q,←up,len,chain,pow_zero,pow_one,oneW] using H.five
    have hw : w∈Q := by
      rw [split]
      have inc : K ∙ w ≤ (P⊔(K ∙ w))⊔(K ∙ C w) := le_sup_right.trans le_sup_left
      exact inc (Submodule.mem_span_singleton_self w)
    refine ⟨w,hw,fun x v hv=>?_⟩
    change v∈Q at hv
    rw [split] at hv
    obtain ⟨z,hz,g,hg,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨u,hu,f,hf,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hg
    refine ⟨u,hu,a+d*x,fun i hi=>?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,C,diag_apply,hi]
    ring
  · let S := P⊔P.map C
    have sp : P<S := lt_of_le_of_ne le_sup_left (fun eq=>stable (le_sup_right.trans eq.ge))
    have sq : S≤Q := sup_le sub (Submodule.map_le_iff_le_comap.mpr (diag_zeroSpace A 4))
    have bound : finrank K Q≤finrank K S+1 := by
      have h := Submodule.finrank_lt_finrank_of_lt sp
      omega
    obtain ⟨w,hw,read⟩ := exists_add_smul_of_rank_gap sq bound
    refine ⟨w,hw,fun x v hv=>?_⟩
    obtain ⟨z,hz,a,rfl⟩ := read v hv
    obtain ⟨u,hu,_,⟨d,hd,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨u+x • d,P.add_mem hu (P.smul_mem x hd),a,fun i hi=>?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,C,diag_apply,hi]

/-- The same single new direction works for the full numerical space.
The clock-polynomial term is constant on the selected fibre and hence
already represented by the lower numerical space. -/
theorem actual_quartic_three_quintic_fibre_affine
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=3) (f6 : WidthPureRank A 6=6) :
    ∃ w∈treeSpace A 5, ∀ x : K, ∀ v∈treeSpace A 5,
      ∃ u∈treeSpace A 4, ∃ a : K, ∀ i, nodes A i=x → v i=u i+a*w i := by
  obtain ⟨w,hw,read⟩ := actual_quartic_three_pure_quintic_fibre_affine strict ho f4 f6
  refine ⟨w,zeroSpace_le_treeSpace A 5 hw,fun x v hv=>?_⟩
  rw [treeSpace_coeff_sup ho (q:=5) (by decide)] at hv
  obtain ⟨_,⟨a,rfl⟩,g,hg,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨u,hu,k,eq⟩ := read x g hg
  let C : K := ∑ j : Fin 6, a j*x^j.val
  have one : (1 : Fin 18 → K)∈treeSpace A 4 := by
    change Φ FiniteRootedTree.leaf A∈_
    exact Φ_mem_treeSpace A _ (by decide)
  refine ⟨C • (1 : Fin 18 → K)+u,
    (treeSpace A 4).add_mem ((treeSpace A 4).smul_mem C one)
      (zeroSpace_le_treeSpace A 4 hu),k,fun i hi=>?_⟩
  have poly : coeffEval A 5 a i=C := by
    simp only [C,coeffEval_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,normTree_clockTree,hi]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,poly,eq i hi,
    add_assoc]

#print axioms actual_quartic_three_pure_quintic_fibre_affine
#print axioms actual_quartic_three_quintic_fibre_affine

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
