module

public import Mathlib.LinearAlgebra.Matrix.Block
import Lean.Elab.Tactic.Omega

public section

/-! # Principal restrictions and the first Schur bands -/

namespace RKResearch.Certified.Graded

/-- A convex interval restriction preserves products with
chronologically ordered support, also for a rectangular block.
The omitted intermediate indices have a zero factor. -/
theorem ordered_rectangular_mul_toBlock_of_interval
    {R I J H P : Type*} [Semiring R] [Fintype J] [LinearOrder P]
    (A : Matrix I J R) (B : Matrix J H R)
    (r : I → P) (s : J → P) (t : H → P)
    (lowerA : ∀ i j, r i<s j → A i j=0)
    (lowerB : ∀ j k, s j<t k → B j k=0)
    (side : P → Prop) [DecidablePred side]
    (interval : ∀ {i j k : P}, side i → side j → i≤k → k≤j → side k) :
    (A*B).toBlock (side ∘ r) (side ∘ t)=
      A.toBlock (side ∘ r) (side ∘ s)*B.toBlock (side ∘ s) (side ∘ t) := by
  classical
  ext i j
  change (∑ k : J, A i.val k*B k j.val) =
    ∑ k : {k // side (s k)}, A i.val k.val*B k.val j.val
  have off : (∑ k : {k // ¬side (s k)}, A i.val k.val*B k.val j.val)=0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases lo : s k.val<t j.val
    · rw [lowerB _ _ lo,mul_zero]
    · have hi : r i.val<s k.val := lt_of_not_ge
        (fun h => k.property (interval j.property i.property (le_of_not_gt lo) h))
      rw [lowerA _ _ hi,zero_mul]
  have both := Fintype.sum_subtype_add_sum_subtype (side ∘ s) (fun k => A i.val k*B k j.val)
  change (∑ k : {k // side (s k)}, A i.val k.val*B k.val j.val)+
    (∑ k : {k // ¬side (s k)}, A i.val k.val*B k.val j.val)=
    ∑ k : J, A i.val k*B k j.val at both
  rw [off,add_zero] at both
  exact both.symm

/-- A convex principal restriction preserves products of lower
triangular matrices. Cuts and the open interval defining an
effective link are both instances of the same restriction. -/
theorem lower_triangular_mul_toBlock_of_interval
    {R I : Type*} [Semiring R] [Fintype I] [LinearOrder I]
    (A B : Matrix I I R) (lowerA : A.IsLowerTriangular) (lowerB : B.IsLowerTriangular)
    (side : I → Prop) [DecidablePred side]
    (interval : ∀ {i j k : I}, side i → side j → i≤k → k≤j → side k) :
    (A*B).toBlock side side=A.toBlock side side*B.toBlock side side :=
  ordered_rectangular_mul_toBlock_of_interval A B id id id
    (fun _ _ h => lowerA h) (fun _ _ h => lowerB h) side interval

/-- In filtered order, the lower-unit weight does not change the
first nonzero band of a product of two strict Schur factors.
Every second-subdiagonal entry is the product of the literal
consecutive effective links. -/
theorem schur_weighted_square_first_two_bands
    {R : Type*} [Semiring R] {n : ℕ} (L W : Matrix (Fin n) (Fin n) R)
    (strict : ∀ i j, i≤j → L i j=0)
    (lower : W.IsLowerTriangular) (diag : ∀ i, W i i=1) :
    (∀ i j, i.val≤j.val+1 → (L*W*L) i j=0) ∧
      ∀ i k j, i.val=k.val+1 → k.val=j.val+1 → (L*W*L) i j=L i k*L k j := by
  classical
  let A := L*W
  have upper (i j : Fin n) (ij : i≤j) : A i j=0 := by
    change (L*W) i j=0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases ik : i≤k
    · rw [strict _ _ ik,zero_mul]
    · rw [lower ((lt_of_not_ge ik).trans_le ij),mul_zero]
  have edge (i j : Fin n) (ij : i.val=j.val+1) : A i j=L i j := by
    change (L*W) i j=L i j
    rw [Matrix.mul_apply,Finset.sum_eq_single j]
    · rw [diag,mul_one]
    · intro k _ ne
      by_cases ik : i≤k
      · rw [strict _ _ ik,zero_mul]
      · have lt : k.val < i.val := lt_of_not_ge ik
        have neq : k.val≠j.val := fun eq => ne (Fin.ext eq)
        have kj : k<j := by show k.val < j.val; omega
        rw [lower kj,mul_zero]
    · simp
  constructor
  · intro i j ij
    change (A*L) i j=0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases kj : k≤j
    · rw [strict _ _ kj,mul_zero]
    · have iK : i≤k := by
        have lt : j.val < k.val := lt_of_not_ge kj
        show i.val≤k.val
        omega
      rw [upper _ _ iK,zero_mul]
  · intro i k j ik kj
    change (A*L) i j=L i k*L k j
    rw [Matrix.mul_apply,Finset.sum_eq_single k]
    · rw [edge i k ik]
    · intro a _ ne
      by_cases aj : a≤j
      · rw [strict _ _ aj,mul_zero]
      · have la : j.val < a.val := lt_of_not_ge aj
        have neq : a.val≠k.val := fun eq => ne (Fin.ext eq)
        have ia : i≤a := by show i.val≤a.val; omega
        rw [upper _ _ ia,zero_mul]
    · simp

end RKResearch.Certified.Graded
