module
public import RKCert.ReviewedNative.AlgebraSampling

@[expose] public section
namespace RKResearch.Certified.PrefixLayers
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling
open RKResearch.Certified.Graded
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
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
special case of the dependent algebra sampling theorem. -/
theorem exists_erk_prefix (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p : ℕ) (hp : 0<p) :
    ∃ A' : Matrix (Fin (p*s)) (Fin (p*s)) K, ∃ b',
      (∀ i j,i≤ j → A' i j=0) ∧
      (∀ t : FiniteRootedTree,t.order.val≤p→ b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  have h := exists_erk_from_samples
    (J:=fun _ : Fin p=>Fin s) (mat A) (row b)
    (fun _=>mat A) (fun _=>LinearMap.id) hp
    (fun i t ht=>sampleWeight_self (mat A) t)
  have hcard : (∑ _ : Fin p,Fintype.card (Fin s))=p*s := by simp
  rw [hcard] at h
  simpa [algebraWeight_mat,row_apply] using h

/-- The shifted identity-reconstruction construction gives a
prescribed-diagonal SDIRK realization of every prefix. -/
theorem exists_sdirk_prefix (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (p : ℕ) (hp : 0<p) (a : K) :
    ∃ A' : Matrix (Fin (p*s)) (Fin (p*s)) K, ∃ b',
      (∀ i j,i<j → A' i j=0) ∧ (∀ i,A' i i=a) ∧
      (∀ t : FiniteRootedTree,t.order.val≤p→ b' ⬝ᵥΦ t A'=b ⬝ᵥΦ t A) := by
  have h := exists_sdirk_from_samples
    (J:=fun _ : Fin p=>Fin s) (mat A) (row b) a
    (fun _=>mat A-a • LinearMap.id) (fun _=>LinearMap.id) hp
    (fun i t ht=>sampleWeight_self (mat A-a • LinearMap.id) t)
  have hcard : (∑ _ : Fin p,Fintype.card (Fin s))=p*s := by simp
  rw [hcard] at h
  simpa [algebraWeight_mat,row_apply] using h

end
end RKResearch.Certified.PrefixLayers
