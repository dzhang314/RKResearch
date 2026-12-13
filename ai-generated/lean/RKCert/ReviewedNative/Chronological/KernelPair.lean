module

public import Mathlib.LinearAlgebra.Matrix.Rank

import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K I J H : Type*} [Field K] [Fintype I]

/-- Two subspaces contain a nontrivially paired row and column if
their dimensions sum to more than the number of coordinates. -/
theorem exists_dotProduct_ne_zero_of_finrank_add
    (L R : Submodule K (I → K))
    (hdim : Fintype.card I < finrank K L + finrank K R) :
    ∃ u ∈ L, ∃ v ∈ R, dotProduct u v ≠ 0 := by
  classical
  by_contra h
  let d := dotProductEquiv K I
  have hAnn : L.map d.toLinearMap ≤ R.dualAnnihilator := by
    rintro f ⟨u, hu, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    change dotProduct u v = 0
    by_contra hne
    exact h ⟨u, hu, v, hv, hne⟩
  have hle : finrank K L ≤ finrank K R.dualAnnihilator :=
    (d.finrank_map_eq L).symm.trans_le (Submodule.finrank_mono hAnn)
  have heq := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  rw [Module.finrank_fintype_fun_eq_card] at heq
  omega

/-- The left kernel of a block with row index I and the right kernel
of a block with column index I pair nontrivially if the sum of the two
block ranks is strictly smaller than the size of I. -/
theorem exists_kernel_pair_of_rank_add_lt_card [Fintype J] [Fintype H]
    (P : Matrix I J K) (Q : Matrix H I K)
    (hrank : P.rank + Q.rank < Fintype.card I) :
    ∃ (u v : I → K), P.vecMul u = 0 ∧ Q.mulVec v = 0 ∧ dotProduct u v ≠ 0 := by
  have hp := P.transpose.mulVecLin.finrank_range_add_finrank_ker
  have hq := Q.mulVecLin.finrank_range_add_finrank_ker
  change P.transpose.rank + finrank K P.transpose.mulVecLin.ker = finrank K (I → K) at hp
  change Q.rank + finrank K Q.mulVecLin.ker = finrank K (I → K) at hq
  rw [Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at hp
  rw [Module.finrank_fintype_fun_eq_card] at hq
  obtain ⟨u, hu, v, hv, huv⟩ := exists_dotProduct_ne_zero_of_finrank_add
    P.transpose.mulVecLin.ker Q.mulVecLin.ker (by omega)
  exact ⟨u, v, by simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVec_transpose] using hu,
    by simpa only [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv, huv⟩

end RKResearch.Certified.Graded.Chronological
