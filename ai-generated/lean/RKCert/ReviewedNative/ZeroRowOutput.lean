module
public import RKResearch.OrderConditions
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.ZeroRowOutput
open RKResearch FiniteRootedTree
open scoped Matrix
variable {I R : Type*} [Fintype I]

section Semiring
variable [CommSemiring R]

/-- Every nonleaf weight vector vanishes at a zero matrix row. -/
theorem nonleaf_zero (A : Matrix I I R) (i : I)
    (hA : ∀ j,A i j=0) (t : FiniteRootedTree) (ht : t≠leaf) :
    Φ t A i=0 := by
  cases t with
  | leaf => exact False.elim (ht rfl)
  | butcherProduct a b => simp [Φ,Matrix.mulVec,dotProduct,hA]

/-- Changing only a zero-row output coefficient preserves every
nonleaf elementary weight. -/
theorem change_nonleaf (A : Matrix I I R) (i : I)
    (hA : ∀ j,A i j=0) (b v : I→R) (hv : ∀ j,j≠i→v j=b j)
    (t : FiniteRootedTree) (ht : t≠leaf) :
    v ⬝ᵥ Φ t A=b ⬝ᵥ Φ t A := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j; simp [nonleaf_zero A i hA t ht]
  · rw [hv j h]

end Semiring

section Ring
variable [CommRing R] [DecidableEq I]

def corrected (b : I→R) (i : I) : I→R :=
  fun j => b j + if j=i then 1-∑ k,b k else 0

theorem corrected_sum (b : I→R) (i : I) :
    ∑ j,corrected b i j=1 := by
  simp [corrected,Finset.sum_add_distrib]

theorem corrected_elementary (A : Matrix I I R) (i : I)
    (hA : ∀ j,A i j=0) (b : I→R) (t : FiniteRootedTree) (ht : t≠leaf) :
    corrected b i ⬝ᵥ Φ t A=b ⬝ᵥ Φ t A := by
  apply change_nonleaf A i hA b _ _ t ht
  intro j hj
  simp [corrected,hj]

end Ring
end RKResearch.Certified.ZeroRowOutput
