module
public import RKCert.ReviewedNative.ResidueOptimalWidth
public import RKCert.ReviewedNative.SignatureHeightModel
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
namespace RKResearch.Certified.SemilocalUniversalWidth
open RKResearch FiniteRootedTree PrefixRowModule PrefixBatch IdealPrefixReduction ResidueOptimalWidth Module
open scoped Matrix Classical BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

theorem outModule_top_iff {s p : ℕ} (A : Matrix (Fin s) (Fin s) R) :
    (outModule A p).range=⊤ ↔ (outputMap A p).range=feasible R p := by
  have he : (outModule A p).range.map (feasible R p).subtype = (outputMap A p).range := by
    rw [←LinearMap.range_comp]
    rfl
  have ht := Submodule.map_subtype_top (feasible R p)
  constructor
  · intro h
    rw [h,ht] at he
    exact he.symm
  · intro h
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective (feasible R p))
    rw [he,ht]
    exact h

/-- Pad an explicit stage matrix to a larger width, retaining all old
stage prefixes. The construction is independent of the ideal. -/
theorem pad_erk {s n p : ℕ} (A : Matrix (Fin s) (Fin s) R)
    (hA : ∀ i j,i≤j → A i j=0) (hs : s≤n) :
    ∃ B : Matrix (Fin n) (Fin n) R,
      (∀ i j,i≤j → B i j=0) ∧
      ∀ i,∃ j,stagePrefix B j (p+1)=stagePrefix A i (p+1) := by
  have hsn : s+(n-s)=n := by omega
  obtain ⟨B,hB,hOld,_⟩ := append_available_erk_rows (k:=n-s) (p:=p) A hA
    (fun _ => 0) (fun _ => Submodule.zero_mem _)
  let e : Fin (s+(n-s)) ≃ Fin n := finCongr hsn
  refine ⟨B.submatrix e.symm e.symm,?_,fun i=>⟨e (finSumFinEquiv (Sum.inl i)),?_⟩⟩
  · intro i j hij
    apply hB
    change (e.symm i).val ≤ (e.symm j).val
    exact hij
  · funext t
    change Φ t.val (B.submatrix e.symm e.symm) (e (finSumFinEquiv (Sum.inl i))) =
      Φ t.val A i
    rw [←TreeOrderEquiv.stage e.symm B]
    change Φ t.val B (e.symm (e (finSumFinEquiv (Sum.inl i)))) = _
    rw [e.symm_apply_apply]
    exact congrFun (hOld i) t

theorem span_of_pad (J : Ideal R) {s n p : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (B : Matrix (Fin n) (Fin n) R)
    (h : ∀ i,∃ j,stagePrefix B j p=stagePrefix A i p)
    (hA : Submodule.span (R ⧸ J) (Set.range (stageResidue J A p))=⊤) :
    Submodule.span (R ⧸ J) (Set.range (stageResidue J B p))=⊤ := by
  apply top_unique
  rw [←hA]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := h i
  refine ⟨j,?_⟩
  change reduce J (stageInModule B p j)=reduce J (stageInModule A p i)
  congr 1
  exact Subtype.ext hj

/-- CRT selectors for any finite family of pairwise distinct maximal
ideals. -/
theorem maximal_selectors {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hm : ∀ i,(I i).IsMaximal) (hi : Function.Injective I) :
    ∃ e : ι → R, (∀ i j,i≠j → e j∈I i) ∧ (∀ i,1-e i∈I i) := by
  classical
  have hpair : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    intro i j hij
    letI : (I i).IsMaximal := hm i
    letI : (I j).IsMaximal := hm j
    exact Ideal.isCoprime_of_isMaximal (fun h=>hij (hi h))
  have hex (j : ι) : ∃ r : R,∀ i,r-(if i=j then 1 else 0)∈I i :=
    Ideal.exists_forall_sub_mem_ideal hpair _
  choose e he using hex
  refine ⟨e,?_,?_⟩
  · intro i j hij
    simpa [hij] using he j i
  · intro i
    simpa [neg_sub] using (I i).neg_mem (he i i)

/-- Maximum of the intrinsic dimensions for a finite ideal family. -/
def width {ι : Type*} [Fintype ι] (I : ι → Ideal R) (p : ℕ) : ℕ :=
  Finset.univ.sup (fun i => finrank (R ⧸ I i) (PrefixReduction (I i) p))

/-- Simultaneously attain the maximal residue width at any finite
family of distinct maximal ideals, even over a non-semilocal ring. -/
theorem exists_residue_family_erk {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hm : ∀ i,(I i).IsMaximal) (hi : Function.Injective I)
    (p : ℕ) (hf : Module.Finite R (feasible R (p+1))) :
    ∃ A : Matrix (Fin (width I (p+1))) (Fin (width I (p+1))) R,
      (∀ i j,i≤j → A i j=0) ∧
      ∀ k,Submodule.span (R ⧸ I k) (Set.range (stageResidue (I k) A (p+1)))=⊤ := by
  classical
  let N := width I (p+1)
  have hex (i : ι) : ∃ A : Matrix (Fin N) (Fin N) R,
      (∀ i j,i≤j → A i j=0) ∧
      Submodule.span (R ⧸ I i) (Set.range (stageResidue (I i) A (p+1)))=⊤ := by
    letI : (I i).IsMaximal := hm i
    obtain ⟨s,A,hs,hA,hspan,_⟩ := ResidueOptimalWidth.exists_optimal_erk (I i) (p+1) hf
    have hsN : s≤N := by
      rw [hs]
      exact Finset.le_sup (f:=fun j=>finrank (R ⧸ I j) (PrefixReduction (I j) (p+1))) (Finset.mem_univ i)
    obtain ⟨B,hB,hOld⟩ := pad_erk (p:=p) A hA hsN
    exact ⟨B,hB,span_of_pad (I i) A B hOld hspan⟩
  choose A hA hspan using hex
  obtain ⟨e,he0,he1⟩ := maximal_selectors I hm hi
  obtain ⟨B,hB,hcong⟩ := PolynomialPrefixCongruence.patch_stage_prefixes A I e p he0 he1
  refine ⟨B,fun i j hij => hB i j (fun k => hA k i j hij),?_⟩
  intro k
  have heq : stageResidue (I k) B (p+1)=stageResidue (I k) (A k) (p+1) := by
    funext i
    exact reduce_eq_of_prefix_diff (I k) _ _ (hcong k i)
  rw [heq]
  exact hspan k


/-- Width over a semilocal ring. The indexing of maximal ideals is
explicit; any finite enumeration with no duplicates and containing
all maximal ideals suffices. -/
theorem exists_optimal_erk {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hm : ∀ i,(I i).IsMaximal) (hi : Function.Injective I)
    (hall : ∀ (J : Ideal R) [J.IsMaximal],∃ i,I i=J)
    (p : ℕ) (hf : Module.Finite R (feasible R (p+1))) :
    ∃ A : Matrix (Fin (width I (p+1))) (Fin (width I (p+1))) R,
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A (p+1)).range=feasible R (p+1) := by
  obtain ⟨A,hA,hspan⟩ := exists_residue_family_erk I hm hi p hf
  refine ⟨A,hA,(outModule_top_iff A).mp ?_⟩
  apply span_all_maximal
  intro J hJ
  obtain ⟨k,rfl⟩ := hall J
  exact (stage_span_iff (I k) A).mp (hspan k)

/-- The same residue dimensions bound every universal tableau, without
any triangularity assumption. -/
theorem universal_lower {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hm : ∀ i,(I i).IsMaximal) {s p : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (hU : (outputMap A p).range=feasible R p) :
    width I p ≤ s := by
  classical
  apply Finset.sup_le
  intro i _
  letI : (I i).IsMaximal := hm i
  apply residue_lower (I i) A
  apply (stage_span_iff (I i) A).mpr
  rw [(outModule_top_iff A).mpr hU,top_sup_eq]

theorem exists_optimal_sdirk [Nontrivial R] {ι : Type*} [Fintype ι] (I : ι → Ideal R)
    (hm : ∀ i,(I i).IsMaximal) (hi : Function.Injective I)
    (hall : ∀ (J : Ideal R) [J.IsMaximal],∃ i,I i=J)
    (p : ℕ) (hf : Module.Finite R (feasible R (p+1))) (a : R) :
    ∃ A : Matrix (Fin (width I (p+1))) (Fin (width I (p+1))) R,
      (∀ i j,i<j → A i j=0) ∧ (∀ i,A i i=a) ∧
      (outputMap A (p+1)).range=feasible R (p+1) := by
  obtain ⟨A,hA,hU⟩ := exists_optimal_erk I hm hi hall p hf
  refine ⟨A+a • 1,?_,?_,SignatureHeightModel.universal_shift A a hU⟩
  · intro i j hij
    change A i j+a*(1 : Matrix (Fin (width I (p+1))) (Fin (width I (p+1))) R) i j=0
    rw [hA i j hij.le,Matrix.one_apply_ne hij.ne,mul_zero,add_zero]
  · intro i
    change A i i+a*(1 : Matrix (Fin (width I (p+1))) (Fin (width I (p+1))) R) i i=a
    rw [hA i i le_rfl,Matrix.one_apply_eq,mul_one,zero_add]

/-- The sharp stage count when the set of maximal ideals is finite. -/
def semilocalWidth (R : Type*) [CommRing R]
    [Finite {J : Ideal R // J.IsMaximal}] (p : ℕ) : ℕ :=
  letI := Fintype.ofFinite {J : Ideal R // J.IsMaximal}
  width (fun J : {J : Ideal R // J.IsMaximal} => J.val) p

theorem semilocal_exact_erk [Finite {J : Ideal R // J.IsMaximal}]
    (p : ℕ) (hf : Module.Finite R (feasible R (p+1))) :
    ∃ A : Matrix (Fin (semilocalWidth R (p+1))) (Fin (semilocalWidth R (p+1))) R,
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A (p+1)).range=feasible R (p+1) := by
  classical
  letI := Fintype.ofFinite {J : Ideal R // J.IsMaximal}
  exact exists_optimal_erk (fun J : {J : Ideal R // J.IsMaximal} => J.val)
    (fun J => J.property) Subtype.val_injective (fun J hJ => ⟨⟨J,hJ⟩,rfl⟩) p hf

theorem semilocal_exact_sdirk [Nontrivial R] [Finite {J : Ideal R // J.IsMaximal}]
    (p : ℕ) (hf : Module.Finite R (feasible R (p+1))) (a : R) :
    ∃ A : Matrix (Fin (semilocalWidth R (p+1))) (Fin (semilocalWidth R (p+1))) R,
      (∀ i j,i<j → A i j=0) ∧ (∀ i,A i i=a) ∧
      (outputMap A (p+1)).range=feasible R (p+1) := by
  classical
  letI := Fintype.ofFinite {J : Ideal R // J.IsMaximal}
  exact exists_optimal_sdirk (fun J : {J : Ideal R // J.IsMaximal} => J.val)
    (fun J => J.property) Subtype.val_injective (fun J hJ => ⟨⟨J,hJ⟩,rfl⟩) p hf a

theorem semilocal_lower [Finite {J : Ideal R // J.IsMaximal}] {s p : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (hU : (outputMap A p).range=feasible R p) :
    semilocalWidth R p ≤ s := by
  classical
  letI := Fintype.ofFinite {J : Ideal R // J.IsMaximal}
  exact universal_lower (fun J : {J : Ideal R // J.IsMaximal} => J.val)
    (fun J => J.property) A hU

end
end RKResearch.Certified.SemilocalUniversalWidth
