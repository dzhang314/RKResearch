module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A single reverse Newton solve for the chronological suffix

Only the trailing pivot rows change. Their inverse pays all
strict-block columns simultaneously and also supplies the old-feed
correction without changing any paid input column.
-/

namespace RKResearch.Certified.NewtonTail

open Polynomial
open scoped Matrix

section Correction

variable {ι κ τ K : Type*} [Field K]

/-- Columns belonging to the last, adjustable group. -/
def suffixBlock (L : Matrix κ (ι ⊕ κ) K) : Matrix κ κ K :=
  fun i j => L i (Sum.inr j)

variable [Fintype κ] [DecidableEq κ]

/-- Extend the inverse of the square suffix by zero on the protected head. -/
noncomputable def suffixInverse (L : Matrix κ (ι ⊕ κ) K) : Matrix (ι ⊕ κ) κ K :=
  fun i j => Sum.elim (fun _ => 0) (fun i => (suffixBlock L)⁻¹ i j) i

theorem mul_suffixInverse [Fintype ι] (L : Matrix κ (ι ⊕ κ) K)
    (unit : IsUnit (suffixBlock L).det) : L * suffixInverse L = 1 := by
  calc
    _ = suffixBlock L * (suffixBlock L)⁻¹ := by
      ext i j
      simp [suffixBlock, suffixInverse, Matrix.mul_apply, Fintype.sum_sum_type]
    _ = 1 := Matrix.mul_nonsing_inv _ unit

/-- Correct only the trailing pivot rows to produce target weighted reads. -/
noncomputable def suffixCorrection [Fintype ι] (L : Matrix κ (ι ⊕ κ) K)
    (U : Matrix (ι ⊕ κ) τ K) (T : Matrix κ τ K) :
    Matrix (ι ⊕ κ) τ K := U + suffixInverse L * (T - L*U)

theorem suffixCorrection_reads [Fintype ι] (L : Matrix κ (ι ⊕ κ) K)
    (unit : IsUnit (suffixBlock L).det)
    (U : Matrix (ι ⊕ κ) τ K) (T : Matrix κ τ K) :
    L * suffixCorrection L U T = T := by
  rw [suffixCorrection, Matrix.mul_add, ← Matrix.mul_assoc,
    mul_suffixInverse L unit, Matrix.one_mul]
  abel

theorem suffixCorrection_keeps_head [Fintype ι] (L : Matrix κ (ι ⊕ κ) K)
    (U : Matrix (ι ⊕ κ) τ K) (T : Matrix κ τ K) (i : ι) (j : τ) :
    suffixCorrection L U T (Sum.inl i) j = U (Sum.inl i) j := by
  simp [suffixCorrection, suffixInverse, Matrix.mul_apply]

/-- An input column already read correctly is unchanged by correction.
No invertibility is needed for this preservation fact. -/
theorem suffixCorrection_keeps_column [Fintype ι] [Fintype τ]
    (L : Matrix κ (ι ⊕ κ) K) (U : Matrix (ι ⊕ κ) τ K) (T : Matrix κ τ K)
    (v : τ → K) (agree : L *ᵥ (U *ᵥ v) = T *ᵥ v) :
    suffixCorrection L U T *ᵥ v = U *ᵥ v := by
  rw [suffixCorrection, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, agree, sub_self,
    Matrix.mulVec_zero, add_zero]

end Correction

section ReverseNewton

variable {ι K : Type*} [Field K] {a : ℕ}

/-- Reverse index zero is the final physical stage. These are exactly
the j knots after the pivot of index j, including at the hull boundary. -/
noncomputable def reverseNodal (x : Fin a → K) (j : ℕ) : K[X] :=
  Lagrange.nodal (Finset.univ.filter fun i : Fin a => i.val < j) x

theorem reverseNodal_at_later (x : Fin a → K) {j : ℕ} {i : Fin a} (later : i.val < j) :
    (reverseNodal x j).eval (x i) = 0 :=
  Lagrange.eval_nodal_at_node (by simp [later])

theorem reverseNodal_at_pivot (x : Fin a → K) (distinct : Function.Injective x)
    (i : Fin a) : (reverseNodal x i.val).eval (x i) ≠ 0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro k hk eq
  have hk' : k.val < i.val := (Finset.mem_filter.mp hk).2
  exact (ne_of_lt hk') (congrArg Fin.val (distinct eq).symm)

/-- Actual weighted rows in the reverse Newton basis of the last a sites. -/
noncomputable def reverseRows (w c : ι ⊕ Fin a → K) : Matrix (Fin a) (ι ⊕ Fin a) K :=
  fun j i => w i * (reverseNodal (c ∘ Sum.inr) j.val).eval (c i)

/-- Target weighted reads of the strict block, including the full
hull for its last equation. -/
noncomputable def reverseStrictTarget (w c : ι ⊕ Fin a → K) : Matrix (Fin a) (ι ⊕ Fin a) K :=
  fun j i => -(w i * (reverseNodal (c ∘ Sum.inr) (j.val+1)).eval (c i)) / ((j.val+1 : ℕ) : K)

theorem reverseRows_suffix_upper (w c : ι ⊕ Fin a → K) :
    (suffixBlock (reverseRows w c)).IsUpperTriangular := by
  intro i j h
  change w (Sum.inr j) * (reverseNodal (c ∘ Sum.inr) i.val).eval ((c ∘ Sum.inr) j) = 0
  rw [reverseNodal_at_later (c ∘ Sum.inr) (i:=j) (j:=i.val) (show j.val < i.val from h), mul_zero]

theorem reverseRows_suffix_unit (w c : ι ⊕ Fin a → K)
    (distinct : Function.Injective (c ∘ Sum.inr))
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0) :
    IsUnit (suffixBlock (reverseRows w c)).det := by
  rw [Matrix.det_of_isUpperTriangular (reverseRows_suffix_upper w c), isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact mul_ne_zero (nonzero i) (reverseNodal_at_pivot _ distinct i)

/-- Realize all paid reverse Newton rows while leaving the entire
protected early block untouched. Reverse index zero is latest, so the
vanishing j ≤ i is exactly chronological strictness on the suffix.
The old head only needs the chronology of its already chosen block. -/
theorem exists_reverse_strictBlock [Fintype ι] (w c : ι ⊕ Fin a → K)
    (distinct : Function.Injective (c ∘ Sum.inr))
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0) (E : Matrix ι ι K) :
    ∃ S : Matrix (ι ⊕ Fin a) (ι ⊕ Fin a) K,
      reverseRows w c * S = reverseStrictTarget w c ∧
      (∀ i j, S (Sum.inl i) (Sum.inl j) = E i j) ∧
      (∀ i j, S (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ i j : Fin a, j ≤ i → S (Sum.inr i) (Sum.inr j) = 0) := by
  classical
  let L := reverseRows w c
  let T := reverseStrictTarget w c
  let S₀ : Matrix (ι ⊕ Fin a) (ι ⊕ Fin a) K := Matrix.fromBlocks E 0 0 0
  have unit : IsUnit (suffixBlock L).det := reverseRows_suffix_unit w c distinct nonzero
  let : Invertible (suffixBlock L) := Matrix.invertibleOfIsUnitDet _ unit
  have upper : ((suffixBlock L)⁻¹).IsUpperTriangular :=
    Matrix.blockTriangular_inv_of_blockTriangular (reverseRows_suffix_upper w c)
  refine ⟨suffixCorrection L S₀ T, suffixCorrection_reads L unit S₀ T, ?_, ?_, ?_⟩
  · intro i j
    exact suffixCorrection_keeps_head L S₀ T i (Sum.inl j)
  · intro i j
    exact suffixCorrection_keeps_head L S₀ T i (Sum.inr j)
  · intro i j line
    have zs (k : ι ⊕ Fin a) : S₀ k (Sum.inr j) = 0 := by
      cases k <;> rfl
    have zLv (k : Fin a) : (L*S₀) k (Sum.inr j) = 0 := by
      simp [Matrix.mul_apply,zs]
    have zt (k : Fin a) (h : j ≤ k) : T k (Sum.inr j) = 0 := by
      change -(w (Sum.inr j) * (reverseNodal (c ∘ Sum.inr) (k.val+1)).eval
        ((c ∘ Sum.inr) j)) / ((k.val+1 : ℕ) : K) = 0
      rw [reverseNodal_at_later _ (Nat.lt_succ_of_le h), mul_zero, neg_zero, zero_div]
    rw [suffixCorrection, Matrix.add_apply, zs, zero_add, Matrix.mul_apply]
    simp only [suffixInverse, Sum.elim_inr, Matrix.sub_apply, zLv, sub_zero]
    apply Finset.sum_eq_zero
    intro k _
    by_cases cut : j ≤ k
    · rw [zt k cut, mul_zero]
    · have hki : k < i := lt_of_lt_of_le (lt_of_not_ge cut) line
      rw [upper hki, zero_mul]

end ReverseNewton

end RKResearch.Certified.NewtonTail
