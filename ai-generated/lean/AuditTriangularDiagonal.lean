module

import RKCert.ReviewedNative.TriangularDiagonal

open Matrix

namespace RKResearch.Certified.TriangularDiagonalAudit

open TriangularDiagonal

private def m : Matrix (Fin 2) (Fin 2) ℚ :=
  fun i j => if i = j then 1 else if i < j then 0 else 2

private def g : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0

-- Non-diagonal, coupled M and a singular, nonzero diagonal G.
example : m 1 0 = 2 ∧ g 1 = 0 ∧ g 0 = 1 := by decide

example :
    let f := (m⁻¹ * diagonal g).toLin'
    f.range.map m.toLin' ⊓ (diagonal g).toLin'.range =
      f.range.map (diagonal g).toLin' := by
  refine map_inter_range_eq_diagonal_map m ?_ (fun i => by simp [m]) g _ ?_
  · intro i j hij
    change i < j at hij
    simp [m, ne_of_lt hij, hij]
  · intro x _
    exact ⟨x, rfl⟩

#print axioms map_eq_inf_range_of_disjoint
#print axioms diagonal_ne_zero_at_first
#print axioms disjoint_ker_range
#print axioms map_inter_range_eq_diagonal_map

end RKResearch.Certified.TriangularDiagonalAudit
