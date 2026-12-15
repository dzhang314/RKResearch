module

public import RKCert.ReviewedNative.Chronological.AnchoredFullBlock
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

/-- Full row arrows and commutation give the corresponding column
properties for the same physical block. -/
theorem full_block_columns {K J : Type*} [Field K] [Fintype J] (M : Matrix J J K)
    (y : J → K) {g : ℕ}
    (rows : M.vecMulLinear.ker = LinearMap.range M.vecMulLinear ∧
      finrank K M.vecMulLinear.ker = g ∧ ∀ v, M.vecMulLinear (y*v) = y * M.vecMulLinear v) :
    M.mulVecLin.ker = LinearMap.range M.mulVecLin ∧ finrank K M.mulVecLin.ker = g ∧
      ∀ v, M.mulVecLin (y*v) = y * M.mulVecLin v := by
  classical
  obtain ⟨full,size,comm⟩ := rows
  have rank : finrank K (LinearMap.range M.mulVecLin) = g := by
    have eq := Matrix.rank_transpose M
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_transpose, ← full, size] at eq
    exact eq.symm
  have cap := M.vecMulLinear.finrank_range_add_finrank_ker
  rw [← full,size] at cap
  have nul := M.mulVecLin.finrank_range_add_finrank_ker
  have dim : finrank K M.mulVecLin.ker = g := by omega
  have zero (v) : M.vecMulLinear (M.vecMulLinear v) = 0 :=
    LinearMap.mem_ker.mp (full.ge (LinearMap.mem_range_self _ v))
  have pair (v w : J → K) : dotProduct (M.vecMulLinear v) w = dotProduct v (M.mulVecLin w) :=
    (Matrix.dotProduct_mulVec v M w).symm
  have swap (v w : J → K) : dotProduct (y*v) w = dotProduct v (y*w) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ac_rfl
  refine ⟨Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ (by omega)),dim,?_⟩
  · rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    have s := pair (M.vecMulLinear (Pi.single i 1)) w
    rw [zero, zero_dotProduct, pair, single_dotProduct, one_mul] at s
    exact s.symm
  · intro v
    funext i
    have s := pair (y * Pi.single i 1) v
    rw [comm,swap,pair,swap,single_dotProduct,one_mul,single_dotProduct,one_mul] at s
    exact s

/-- Column form on the actual final central block. The clock and
physical indices are unchanged. -/
theorem ResidualBand.first_deficient_columns {K : Type*} [Field K] {g d : ℕ}
    (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    let J := {i : Fin (d+1) // g*g+3*g ≤ i.val ∧ i.val < g*g+5*g}
    let y : J → K := fun j => P.x j.val
    let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
      (Subtype.val : J → Fin (d+1))).mulVecLin
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      D.ker = LinearMap.range D ∧ finrank K D.ker = g ∧ ∀ v, D (y*v) = y*D v := by
  intro T C e J y D short
  exact full_block_columns _ y (P.first_deficient_full tri origin top large near short)

end RKResearch.Certified.Graded.Chronological
