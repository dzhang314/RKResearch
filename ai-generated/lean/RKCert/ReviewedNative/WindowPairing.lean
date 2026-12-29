module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.WindowPairing
open scoped BigOperators Matrix
variable {R I J K : Type*} [CommRing R] [Fintype K]

/-- A pairing whose summands vanish outside a set of coordinates
factors through exactly that set, without a field assumption. -/
theorem restrict_mul (L : Matrix I K R) (V : Matrix K J R)
    (S : Finset K) (h : ∀ i j k, k ∉ S → L i k * V k j = 0) :
    L * V = (L.submatrix id (fun k : S => k.val)) *
      (V.submatrix (fun k : S => k.val) id) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort S (fun k => L i k * V k j)]
  exact (Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => h i j k hk)).symm

/-- Rank of an actual matrix of pairings is bounded by the number
of physical coordinates on which both slots can be nonzero. -/
theorem rank_le_window [Fintype I] [Fintype J] [StrongRankCondition R]
    (L : Matrix I K R) (V : Matrix K J R)
    (S : Finset K) (h : ∀ i j k, k ∉ S → L i k * V k j = 0) :
    (L * V).rank ≤ S.card := by
  rw [restrict_mul L V S h]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_coe S))

/-- In a one-coordinate overlap, every two-by-two minor is zero
over arbitrary commutative rings (including rings with zero divisors). -/
theorem singleton_minor (L : Matrix I K R) (V : Matrix K J R)
    (k : K) (h : ∀ i j l, l ≠ k → L i l * V l j = 0) (i i' : I) (j j' : J) :
    (L * V) i j * (L * V) i' j' = (L * V) i j' * (L * V) i' j := by
  classical
  have he (a : I) (b : J) : (L * V) a b = L a k * V k b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · intro l _ hl
      exact h a b l hl
    · simp
  rw [he,he,he,he]
  ring

end RKResearch.Certified.WindowPairing
