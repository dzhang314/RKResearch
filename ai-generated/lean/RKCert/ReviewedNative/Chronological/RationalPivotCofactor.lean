module

public import RKCert.ReviewedNative.Chronological.RationalCofactorBudget

public section

/-! # A primitive scalar final profile divides the normalized cofactor

One selected square solve, with a literal final pivot row, produces
all cofactors in a single adjugate column. The Bézout read on the
final polynomial profile turns their common rational multiplier
into a polynomial after the finite factors have been removed. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial Matrix

/-- For a square polynomial solve normalized at one literal final
row, its cofactor column is the chosen state times the determinant. -/
theorem polynomial_solve_adjugate_column
    {K β : Type*} [Field K] [Fintype β] [DecidableEq β]
    (A : Matrix β β K[X]) (r : β) (v : β → RatFunc K)
    (solve : A.map (algebraMap K[X] (RatFunc K)) *ᵥ v = Pi.single r 1) :
    ∀ i, algebraMap K[X] (RatFunc K) (A.adjugate i r) =
      algebraMap K[X] (RatFunc K) A.det * v i := by
  intro i
  let τ := algebraMap K[X] (RatFunc K)
  have adj : A.adjugate.map τ * A.map τ = τ A.det • (1 : Matrix β β (RatFunc K)) := by
    rw [← Matrix.map_mul,Matrix.adjugate_mul,Matrix.map_smul' τ _ _ (map_mul τ),
      Matrix.map_one τ (map_zero τ) (map_one τ)]
  have eq := congrArg (fun w : β → RatFunc K => w i)
    (show A.adjugate.map τ *ᵥ (A.map τ *ᵥ v) = τ A.det • v by
      rw [Matrix.mulVec_mulVec,adj,Matrix.smul_mulVec,Matrix.one_mulVec])
  rw [solve,Matrix.mulVec_single] at eq
  simpa only [Pi.smul_apply,MulOpposite.op_one,one_smul,smul_eq_mul,Matrix.col_apply,Matrix.map_apply] using eq

/-- The chosen pivot component of a primitive polynomial profile
divides the determinant after removing the same finite factor
from all final-state cofactors. This does not assume polynomial
coordinates for intermediate chain states. -/
theorem polynomial_pivot_profile_divides_residual_cofactor
    {K β ι : Type*} [Field K] [Fintype β] [DecidableEq β] [Fintype ι]
    (A : Matrix β β K[X]) (r : β) (f : ι → β) (j : ι)
    (p u : ι → K[X]) (v : β → RatFunc K) (D : K[X])
    (D0 : D ≠ 0) (p0 : p j ≠ 0)
    (pivot : A r = Pi.single (f j) 1)
    (solve : A.map (algebraMap K[X] (RatFunc K)) *ᵥ v = Pi.single r 1)
    (profile : ∀ i, v (f i) = algebraMap K[X] (RatFunc K) (p i) /
      algebraMap K[X] (RatFunc K) (p j))
    (bezout : ∑ i, u i*p i = 1)
    (factors : ∀ i, D ∣ A.adjugate (f i) r) :
    ∃ q : K[X], A.det = D*q ∧ p j ∣ q := by
  classical
  let τ := algebraMap K[X] (RatFunc K)
  let s := τ A.det / (τ (p j)*τ D)
  choose z hz using factors
  have col (i : ι) : τ (z i) = s*τ (p i) := by
    have eq := polynomial_solve_adjugate_column A r v solve (f i)
    rw [hz i,map_mul,profile] at eq
    have d0 : τ D ≠ 0 := RatFunc.algebraMap_ne_zero D0
    have j0 : τ (p j) ≠ 0 := RatFunc.algebraMap_ne_zero p0
    rw [show s*τ (p i) = (τ A.det * (τ (p i)/τ (p j))) / τ D by
      dsimp only [s]
      rw [div_mul_eq_div_div,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc]]
    exact (eq_div_iff d0).mpr ((mul_comm _ _).trans eq)
  obtain ⟨q,hq⟩ := rational_scalar_polynomial_of_bezout p u z s bezout col
  have divides : z j = p j*q := by
    apply RatFunc.algebraMap_injective
    rw [map_mul,col, hq,mul_comm]
  have cofactor : A.adjugate (f j) r = A.det := by
    rw [Matrix.adjugate_apply,← pivot,Matrix.updateRow_eq_self]
  exact ⟨z j,cofactor ▸ hz j,⟨q,divides⟩⟩

end RKResearch.Certified.Graded.Chronological
