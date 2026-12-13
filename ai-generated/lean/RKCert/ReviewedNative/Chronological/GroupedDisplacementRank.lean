module

public import RKCert.ReviewedNative.Chronological.GroupedPolynomialSeparation
public import RKCert.ReviewedNative.Chronological.PolynomialProductRank

import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! # Rank from chosen chronological block pairs

The left and right vectors have already been chosen and extended by zero.
No cut extraction or block geometry is needed: the grouped polynomial
sandwich is lower triangular with nonzero diagonal, so its determinant
is nonzero. -/

namespace RKResearch.Certified.Graded.Chronological

/-- The number of chosen block pairs lower-bounds the rank of the
constant displacement. The two kernel tests need only hold on the
opposite vectors' supports. -/
theorem card_le_displacement_rank_of_grouped_pairs
    {K ι β : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype β] [LinearOrder β]
    (x : ι → K) (T : Matrix ι ι K) (l r : β → ι → K)
    (hp : ∀ a, (∑ i, l a i * r a i) ≠ 0)
    (hdis : ∀ a b, a < b → ∀ i, l a i * r b i = 0)
    (hl : ∀ a b, a < b → ∀ j, r b j ≠ 0 → ∑ i, l a i * T i j = 0)
    (hr : ∀ a b, a < b → ∀ i, l a i ≠ 0 → ∑ j, T i j * r b j = 0) :
    Fintype.card β ≤ (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank := by
  classical
  obtain ⟨U, V, hupper, hdiag⟩ :=
    exists_groupedDisplacement_separation x T l r hp hdis hl hr
  let M := U * (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).map Polynomial.C * V
  have htri : M.IsLowerTriangular := fun i j hij => hupper i j hij
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular M htri, Finset.prod_ne_zero_iff]
    exact fun i _ => hdiag i
  exact card_le_rank_of_polynomial_product_det_ne_zero _ U V hdet

end RKResearch.Certified.Graded.Chronological
