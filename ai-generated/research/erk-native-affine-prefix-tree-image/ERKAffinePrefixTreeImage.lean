module

public import ERKAffineStrictConjugation
public import ERKLastTwoPairFold

@[expose] public section

/-! # The true numerical tree image under a retained affine conjugation -/
namespace RKResearch.Certified.Graded.Reverse
open RKResearch FiniteRootedTree Module
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K]

/-- Exact physical-prefix transport followed by an invertible affine
coordinate change, up to the grade justified by genuine anchor-tree
agreement. The image is the entire numerical room, not just a span
of selected formal representatives. -/
theorem affine_prefix_treeSpace_image {n s : ℕ}
    {A : Matrix (Fin s) (Fin s) K}
    (strict : ∀ i j, i≤j → A i j=0) (hk : n≤s)
    {a d : Fin n} (ad : a≠d) {μ : K} (μnz : μ≠0) (q g : ℕ)
    (anchors : ∀ t : FiniteRootedTree, (t.order : ℕ)≤q →
      Φ t A (Fin.castLE hk a)=Φ t A (Fin.castLE hk d))
    (budget : g+1≤2*q) :
    treeSpace (affineConjugate (prefixMatrix A hk) a d μ) g =
      (treeSpace A g).map ((affineCoordinateMix a d μ).comp (prefixRestrict hk)) := by
  let B := prefixMatrix A hk
  let B' := affineConjugate B a d μ
  let L : (Fin s→K) →ₗ[K] (Fin n→K) := (affineCoordinateMix a d μ).comp (prefixRestrict hk)
  have matched (t : FiniteRootedTree) (h : (t.order : ℕ)≤q) : Φ t B a=Φ t B d := by
    simpa only [B,Φ_prefix strict hk,prefixRestrict_apply] using anchors t h
  have trace (t : FiniteRootedTree) (h : (t.order : ℕ)≤g+1) : Φ t B'=L (Φ t A) := by
    rw [show Φ t B'=affineCoordinateMix a d μ (Φ t B) from
      affineConjugate_tree_transport ad μnz q matched t (h.trans budget)]
    rw [show Φ t B=prefixRestrict hk (Φ t A) from Φ_prefix strict hk t]
    rfl
  change treeSpace B' g=(treeSpace A g).map L
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,Φ_mem_treeSpace A t ht,(trace t ht).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    change L (Φ t A)∈treeSpace B' g
    rw [←trace t ht]
    exact Φ_mem_treeSpace B' t ht

/-- An explicit inverse on a selected column space certifies that no
dimension is lost in the image. No inverse is required on the full
original stage space. -/
theorem finrank_image_of_exact_readback
    {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (E : Submodule K U) (L : U→ₗ[K] V) (S : V→U)
    (inverse : ∀ u∈E, S (L u)=u) : finrank K (E.map L)=finrank K E := by
  let f := L.comp E.subtype
  have fRange : f.range=E.map L := by
    change (L.comp E.subtype).range=E.map L
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have inj : Function.Injective f := by
    intro v u e
    apply Subtype.ext
    exact (inverse v.val v.property).symm.trans ((congrArg S e).trans (inverse u.val u.property))
  rw [←fRange]
  exact (LinearEquiv.ofInjective f inj).finrank_eq.symm

#print axioms affine_prefix_treeSpace_image
#print axioms finrank_image_of_exact_readback

end
end RKResearch.Certified.Graded.Reverse
