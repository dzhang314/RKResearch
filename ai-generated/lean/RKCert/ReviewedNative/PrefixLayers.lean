module
public import RKCert.ReviewedNative.AlgebraSampling

@[expose] public section
namespace RKResearch.Certified.PrefixLayers
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling
open RKResearch.Certified.Graded
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
section Unshifted
variable {K : Type*} [CommSemiring K]
variable {s : ℕ}

theorem algebraWeight_mat (A : Matrix (Fin s) (Fin s) K) (t : FiniteRootedTree) :
    algebraWeight (mat A) t=Φ t A := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu => simp only [algebraWeight,Φ,ht,hu,mat_apply]

theorem sampleWeight_self (D : (Fin s→K)→ₗ[K] (Fin s→K)) (t : FiniteRootedTree) :
    sampleWeight D D t=algebraWeight D t := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu => simp only [sampleWeight,algebraWeight,ht]

/-- Every s-stage tableau has an explicit realization of its prefix
through order p with p*s stages. This is the identity-reconstruction
special case of the dependent algebra sampling theorem, with one
stage matrix independent of the output weights. -/
theorem exists_erk_prefix_uniform (A : Matrix (Fin s) (Fin s) K)
    (p : ℕ) (hp : 0<p) :
    ∃ A' : Matrix (Fin (p*s)) (Fin (p*s)) K,
      (∀ i j,i≤ j → A' i j=0) ∧
      (∀ b : Fin s→K, ∃ b', ∀ t : FiniteRootedTree,t.order.val≤p→ b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  have h := exists_erk_from_samples_uniform
    (J:=fun _ : Fin p=>Fin s) (mat A)
    (fun _=>mat A) (fun _=>LinearMap.id) hp
    (fun i t ht=>sampleWeight_self (mat A) t)
  have hcard : (∑ _ : Fin p,Fintype.card (Fin s))=p*s := by simp
  rw [hcard] at h
  obtain ⟨A',hA,hout⟩:=h
  refine ⟨A',hA,fun b=>?_⟩
  simpa [algebraWeight_mat,row_apply] using hout (row b)

/-- Every s-stage tableau has an explicit realization of its prefix
through order p with p*s stages. This is the identity-reconstruction
special case of the dependent algebra sampling theorem. -/
theorem exists_erk_prefix (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p : ℕ) (hp : 0<p) :
    ∃ A' : Matrix (Fin (p*s)) (Fin (p*s)) K, ∃ b',
      (∀ i j,i≤ j → A' i j=0) ∧
      (∀ t : FiniteRootedTree,t.order.val≤p→ b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  obtain ⟨A',hA,hout⟩:=exists_erk_prefix_uniform A p hp
  obtain ⟨b',hb⟩:=hout b
  exact ⟨A',b',hA,hb⟩

end Unshifted
section Shifted
variable {K : Type*} [CommRing K] {s : ℕ}

/-- The shifted identity-reconstruction construction gives a
prescribed-diagonal SDIRK realization of every prefix. -/
theorem exists_sdirk_prefix_uniform (A : Matrix (Fin s) (Fin s) K)
    (p : ℕ) (hp : 0<p) (a : K) :
    ∃ A' : Matrix (Fin (p*s)) (Fin (p*s)) K,
      (∀ i j,i<j → A' i j=0) ∧ (∀ i,A' i i=a) ∧
      (∀ b : Fin s→K, ∃ b', ∀ t : FiniteRootedTree,t.order.val≤p→ b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  have h := exists_sdirk_from_samples_uniform
    (J:=fun _ : Fin p=>Fin s) (mat A) a
    (fun _=>mat A-a • LinearMap.id) (fun _=>LinearMap.id) hp
    (fun i t ht=>sampleWeight_self (mat A-a • LinearMap.id) t)
  have hcard : (∑ _ : Fin p,Fintype.card (Fin s))=p*s := by simp
  rw [hcard] at h
  obtain ⟨A',hA,hd,hout⟩:=h
  refine ⟨A',hA,hd,fun b=>?_⟩
  simpa [algebraWeight_mat,row_apply] using hout (row b)

/-- The shifted identity-reconstruction construction gives a
prescribed-diagonal SDIRK realization of every prefix. -/
theorem exists_sdirk_prefix (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p : ℕ) (hp : 0<p) (a : K) :
    ∃ A' : Matrix (Fin (p*s)) (Fin (p*s)) K, ∃ b',
      (∀ i j,i<j → A' i j=0) ∧ (∀ i,A' i i=a) ∧
      (∀ t : FiniteRootedTree,t.order.val≤p→ b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  obtain ⟨A',hA,hd,hout⟩:=exists_sdirk_prefix_uniform A p hp a
  obtain ⟨b',hb⟩:=hout b
  exact ⟨A',b',hA,hd,hb⟩

end Shifted
end
end RKResearch.Certified.PrefixLayers
