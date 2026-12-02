module

public import RKCert.ReviewedNative.RowAnnihilator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Strict compression preserves one extra grade of numerical profiles

No assertion of ordinary order is used to transport the next rooted size.
At that size the missing output is not reconstructed unless its old
physical output weight was zero.
-/
namespace RKResearch.Certified.Graded
open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n p : ℕ}

/-- The exact linear coefficient replacing the missing old stage value. -/
def finiteRelationReplacement
    (r : Fin (n+1) → K) (i : Fin (n+1)) (k : Fin n) : K :=
  (-(r i)⁻¹) * r (i.succAbove k)

/-- Keep all other rows in physical order, and replace the dropped
input column by the paid linear relation. -/
def finiteRelationMatrix
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (r : Fin (n+1) → K) (i : Fin (n+1)) : Matrix (Fin n) (Fin n) K :=
  fun j k => A (i.succAbove j) (i.succAbove k) +
    A (i.succAbove j) i * finiteRelationReplacement r i k

private theorem finite_next_row_sum (r w v : Fin (n+1) → K) (i : Fin (n+1))
    (active : r i ≠ 0) (rel : (∑ j, r j * v j) = 0) :
    (∑ k : Fin n, (w (i.succAbove k) + w i * finiteRelationReplacement r i k)
      * v (i.succAbove k)) = ∑ j, w j * v j := by
  classical
  have rz := rel
  rw [Fin.sum_univ_succAbove _ i] at rz
  have rs : (∑ k : Fin n, r (i.succAbove k)*v (i.succAbove k)) = -(r i*v i) := by
    calc
      _ = (r i*v i+∑ k : Fin n,r (i.succAbove k)*v (i.succAbove k))-r i*v i := by ring
      _ = _ := by rw [rz]; ring
  have fill : (∑ k : Fin n, finiteRelationReplacement r i k * v (i.succAbove k))=v i := by
    simp_rw [finiteRelationReplacement,mul_assoc]
    rw [← Finset.mul_sum,rs]
    simp [active,← mul_assoc]
  calc
    _ = (∑ k : Fin n, w (i.succAbove k)*v (i.succAbove k)) +
           w i * ∑ k : Fin n, finiteRelationReplacement r i k * v (i.succAbove k) := by
      simp_rw [add_mul,mul_assoc]
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      rw [fill,Fin.sum_univ_succAbove _ i,add_comm]

/-- A true relation on columns of size at most p identifies the actual
retained numerical columns through size p+1. This has no order hypothesis. -/
theorem finite_tree_relation_next_profiles
    {A : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (r : Fin (n+1) → K) (i : Fin (n+1))
    (active : r i ≠ 0) (latest : ∀ j, i < j → r j = 0)
    (rel : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p →
      (∑ j, r j * Φ t A j) = 0) :
    (∀ j k, j ≤ k → finiteRelationMatrix A r i j k = 0) ∧
    (∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p+1 →
      ∀ j : Fin n, Φ t (finiteRelationMatrix A r i) j = Φ t A (i.succAbove j)) := by
  classical
  constructor
  · intro j k jk
    have ord : i.succAbove j ≤ i.succAbove k := (Fin.succAboveOrderEmb i).monotone jk
    change A (i.succAbove j) (i.succAbove k) +
      A (i.succAbove j) i * finiteRelationReplacement r i k = 0
    rw [strict _ _ ord,zero_add]
    by_cases before : i.succAbove j ≤ i
    · rw [strict _ _ before,zero_mul]
    · rw [finiteRelationReplacement,latest _ ((lt_of_not_ge before).trans_le ord),
        mul_zero,mul_zero]
  · intro t ht j
    induction t generalizing j with
    | leaf => rfl
    | butcherProduct u v hu hv =>
      have size : (u.order : ℕ) + (v.order : ℕ) ≤ p+1 := by
        simpa only [FiniteRootedTree.order,PNat.add_coe] using ht
      have vp : (v.order : ℕ) ≤ p := by have := u.order.pos; omega
      have ularge : (u.order : ℕ) ≤ p+1 := by omega
      have vlarge : (v.order : ℕ) ≤ p+1 := by omega
      simp only [Φ,Pi.mul_apply,hu ularge,Matrix.mulVec,dotProduct,hv vlarge]
      congr 1
      exact finite_next_row_sum r (A (i.succAbove j)) (Φ v A) i active (rel v vp)

/-- An omitted raw output coordinate can also be dropped at the
next elementary weight. This is stronger than numerical transport
only because the actual omitted original b coefficient is zero. -/
theorem finite_tree_relation_raw_next_order
    {A : Matrix (Fin (n+1)) (Fin (n+1)) K} {b : Fin (n+1) → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder (p+1) A b)
    (r : Fin (n+1) → K) (i : Fin (n+1))
    (active : r i ≠ 0) (latest : ∀ j, i < j → r j = 0) (raw : b i=0)
    (rel : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ p →
      (∑ j, r j * Φ t A j) = 0) :
    (∀ j k, j ≤ k → finiteRelationMatrix A r i j k = 0) ∧
    HasOrder (p+1) (finiteRelationMatrix A r i) (fun j => b (i.succAbove j)) := by
  obtain ⟨str,same⟩ := finite_tree_relation_next_profiles strict r i active latest rel
  refine ⟨str,?_⟩
  intro t ht
  have eq : (fun j => b (i.succAbove j)) ⬝ᵥ Φ t (finiteRelationMatrix A r i) =
      b ⬝ᵥ Φ t A := by
    simp only [dotProduct,same t ht]
    rw [Fin.sum_univ_succAbove _ i,raw,zero_mul,zero_add]
  change (t.factorial : K) * ((fun j => b (i.succAbove j)) ⬝ᵥ
    Φ t (finiteRelationMatrix A r i)) = 1
  rw [eq]
  exact ho t ht

#print axioms finite_tree_relation_next_profiles
#print axioms finite_tree_relation_raw_next_order

end
end RKResearch.Certified.Graded
