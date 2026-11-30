module
public import RKCert.ReviewedNative.StagePadding

@[expose] public section
namespace RKResearch.Certified.StagePadding

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

variable {R : Type*} [CommSemiring R] {s n p : ℕ}

/-- Append isolated stages carrying the *same* diagonal. The old upper-right
block is zero; the new block is diagonal, not the zero extension. -/
def commonDiagonalPad (A : Matrix (Fin s) (Fin s) R) (n : ℕ) (γ : R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if i.val<s then zeroPadMatrix A n i j else if i=j then γ else 0

theorem commonDiagonalPad_prefixRow (A : Matrix (Fin s) (Fin s) R) (h : s≤n) (γ : R)
    (i : Fin s) (j : Fin n) :
    commonDiagonalPad A n γ (Fin.castLE h i) j = zeroPadMatrix A n (Fin.castLE h i) j := by
  simp [commonDiagonalPad,i.isLt]

theorem commonDiagonalPad_lower (A : Matrix (Fin s) (Fin s) R) (h : s≤n) (γ : R)
    (ha : A.IsLowerTriangular) : (commonDiagonalPad A n γ).IsLowerTriangular := by
  intro i j ij
  by_cases hi : i.val<s
  · simpa only [commonDiagonalPad,ite_eq_left hi] using (zeroPadMatrix_lower_iff h).mpr ha ij
  · have ne : i≠j := by
      intro e
      subst j
      exact lt_irrefl _ ij
    simp [commonDiagonalPad,hi,ne]

theorem commonDiagonalPad_diag (A : Matrix (Fin s) (Fin s) R) (γ : R)
    (hd : ∀ i,A i i=γ) (i : Fin n) : commonDiagonalPad A n γ i i=γ := by
  by_cases hi : i.val<s
  · simp [commonDiagonalPad,hi,zeroPadMatrix,zeroPadVec,hd]
  · simp [commonDiagonalPad,hi]

theorem commonDiagonalPad_mulVec_castLE (A : Matrix (Fin s) (Fin s) R)
    (h : s≤n) (γ : R) (v : Fin n→R) (i : Fin s) :
    (commonDiagonalPad A n γ *ᵥ v) (Fin.castLE h i)=(A *ᵥ (v ∘ Fin.castLE h)) i := by
  rw [←zeroPadMatrix_mulVec_castLE A h v i]
  simp only [Matrix.mulVec,dotProduct,commonDiagonalPad_prefixRow A h γ i]

theorem Φ_commonDiagonalPad_castLE (A : Matrix (Fin s) (Fin s) R) (h : s≤n) (γ : R)
    (t : FiniteRootedTree) (i : Fin s) :
    Φ t (commonDiagonalPad A n γ) (Fin.castLE h i)=Φ t A i := by
  induction t generalizing i with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    have eq : Φ u (commonDiagonalPad A n γ) ∘ Fin.castLE h=Φ u A := funext hu
    rw [Φ,Φ,Pi.mul_apply,Pi.mul_apply,ht i,commonDiagonalPad_mulVec_castLE,eq]

theorem dotProduct_Φ_commonDiagonalPad (A : Matrix (Fin s) (Fin s) R) (b : Fin s→R)
    (h : s≤n) (γ : R) (t : FiniteRootedTree) :
    zeroPadVec b n ⬝ᵥ Φ t (commonDiagonalPad A n γ)=b ⬝ᵥ Φ t A := by
  unfold dotProduct
  rw [←sum_prefix_zero_tail h _ (fun j hj=>by rw [zeroPadVec_tail b hj,zero_mul])]
  simp only [zeroPadVec_castLE,Φ_commonDiagonalPad_castLE]

/-- The exact same ordinary reviewed order predicate is preserved and reflected. -/
theorem hasOrder_commonDiagonalPad_iff {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R}
    (h : s≤n) (γ : R) :
    HasOrder p (commonDiagonalPad A n γ) (zeroPadVec b n) ↔ HasOrder p A b := by
  unfold HasOrder
  simp only [dotProduct_Φ_commonDiagonalPad A b h γ]

/-- Transport an exact-width obstruction in the common nonzero diagonal
class, using no zero diagonal assumptions or endpoint rescaling. -/
theorem strict_sdirk_stages_gt_of_exact_exclusion
    (exclude : ∀ (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R) (γ : R),
      HasOrder p A b → A.IsLowerTriangular → (∀ i,A i i=γ) → γ≠0 → False)
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R} {γ : R}
    (ho : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : n<s := by
  by_contra! h
  exact exclude _ _ γ ((hasOrder_commonDiagonalPad_iff h γ).2 ho)
    (commonDiagonalPad_lower A h γ ha) (commonDiagonalPad_diag A γ hd) hγ

#print axioms hasOrder_commonDiagonalPad_iff
#print axioms strict_sdirk_stages_gt_of_exact_exclusion

end RKResearch.Certified.StagePadding
end
