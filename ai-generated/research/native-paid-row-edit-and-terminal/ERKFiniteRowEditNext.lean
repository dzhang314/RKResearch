module

public import RKCert.ReviewedNative.RowAnnihilator

@[expose] public section

/-! # A paid row edit preserves the next entire numerical grade -/
namespace RKResearch.Certified.Graded
open RKResearch FiniteRootedTree Reverse
open scoped Matrix FiniteRootedTree

noncomputable section
variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b : ι → K} {k p : ℕ}

/-- Every rooted numerical profile is unchanged one size beyond a
genuine paid row relation after a rank-one incoming edit. No stage is
removed or relabelled and no explicitness or ordinary order is used. -/
theorem finite_rank_one_edit_next_profiles
    (u r : ι → K) (rel : r ∈ annih (treeSpace A k)) :
    ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ k+2 →
      Φ t (A-Matrix.vecMulVec u r) = Φ t A := by
  intro t ht
  induction t with
  | leaf => rfl
  | butcherProduct t₁ t₂ h₁ h₂ =>
    have both : (t₁.order : ℕ)+(t₂.order : ℕ) ≤ k+2 := by
      simpa only [FiniteRootedTree.order,PNat.add_coe] using ht
    have t₁pos := t₁.order.pos
    have t₂pos := t₂.order.pos
    have rpay : r ⬝ᵥ Φ t₂ A=0 := by
      simpa only [row_apply] using (mem_annih.mp rel _ (Φ_mem_treeSpace A t₂ (by omega)))
    have eq : (A-Matrix.vecMulVec u r) *ᵥ Φ t₂ A = A *ᵥ Φ t₂ A := by
      rw [Matrix.sub_mulVec,Matrix.vecMulVec_mulVec,rpay]
      simp
    simp only [Φ,h₁ (by omega),h₂ (by omega),eq]

/-- In particular a rank-one row edit annihilating the real grade
p−2 numerical space preserves ordinary order p and every original
output weight. Strictness of the changed matrix is a separate issue. -/
theorem finite_rank_one_edit_order
    (ho : HasOrder p A b) (atLeast : 2 ≤ p)
    (u r : ι → K) (rel : r ∈ annih (treeSpace A (p-2))) :
    HasOrder p (A-Matrix.vecMulVec u r) b := by
  intro t ht
  have e := finite_rank_one_edit_next_profiles u r rel t (by omega)
  change (t.factorial : K) * (b ⬝ᵥ Φ t (A-Matrix.vecMulVec u r)) = 1
  rw [e]
  exact ho t ht

#print axioms finite_rank_one_edit_next_profiles
#print axioms finite_rank_one_edit_order

end
end RKResearch.Certified.Graded
