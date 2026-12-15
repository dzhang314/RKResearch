module

public import RKCert.ReviewedNative.Chronological.ComplementaryPath

import RKCert.ReviewedNative.TreeOrderEquiv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch Chronological
open scoped Matrix

private def moveRowFirst {n : ℕ} (o : Fin (n+1)) : Fin (n+1) ≃ Fin (n+1) :=
  (finSuccEquiv n).trans (finSuccEquiv' o).symm

private theorem moveRowFirst_zero {n : ℕ} (o : Fin (n+1)) : moveRowFirst o 0 = o := by
  simp only [moveRowFirst, Equiv.trans_apply, finSuccEquiv_zero, finSuccEquiv'_symm_none]

private theorem moveRowFirst_succ {n : ℕ} (o : Fin (n+1)) (j : Fin n) :
    moveRowFirst o j.succ = o.succAbove j := by
  simp only [moveRowFirst, Equiv.trans_apply, finSuccEquiv_succ, finSuccEquiv'_symm_some]

private theorem reindex_paid_trees {I J R : Type*} [Fintype I] [Fintype J] [CommSemiring R]
    {T : FiniteRootedTree → Prop} {q : ℕ} {A : Matrix J J R} {b : J → R}
    (ho : HasTreeOrderOn T q A b) (e : I ≃ J) :
    HasTreeOrderOn T q (A.submatrix e e) (b ∘ e) := by
  intro t ht hp
  have read : (b ∘ e) ⬝ᵥ Φ t (A.submatrix e e) = b ⬝ᵥ Φ t A := by
    rw [← TreeOrderEquiv.stage e A]
    exact Equiv.sum_comp e (fun j => b j * Φ t A j)
  rw [read]
  exact ho t ht hp

/-- Moving a literal zero row first preserves lower triangularity, both
paid tree families, and the exceptional-diagonal set's cardinality. -/
theorem HasACWordOrder.dirk_stages_of_fork_complementary_path_of_zero_row_ring
    {R : Type*} [CommRing R] [Nontrivial R] {s p q z : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ho : HasACWordOrder p A b) (fork : HasACWordForkOrder q A b)
    (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ z)
    {o : Fin s} (zeroRow : ∀ j, A o j = 0)
    {forwardMin reverseMin : ℕ} (forkPay : 2*p ≤ q+3*reverseMin+1)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointTailComplementaryPathCredit p z forwardMin reverseMin
      moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s := by
  cases s with
  | zero => exact Fin.elim0 o
  | succ n =>
    let e := moveRowFirst o
    let B := A.submatrix e e
    have tri : B.IsLowerTriangular := by
      intro i j h
      change A (e i) (e j) = 0
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [show e 0 = o from moveRowFirst_zero o]
        exact zeroRow (e j)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact (Fin.not_lt_zero _ h).elim
        · change A (moveRowFirst o i.succ) (moveRowFirst o j.succ) = 0
          simp only [moveRowFirst_succ]
          exact ha (Fin.strictMono_succAbove o (Fin.succ_lt_succ_iff.mp h))
    let U := S.map e.symm.toEmbedding
    have off (i : Fin (n+1)) (hi : i ∉ U) : IsUnit (B i i) := by
      apply units (e i)
      intro he
      exact hi (Finset.mem_map.mpr ⟨e i, he, e.symm_apply_apply i⟩)
    have count : U.card ≤ z := by simpa only [U, Finset.card_map] using hz
    have first : ∀ j, B 0 j = 0 := by
      intro j
      change A (moveRowFirst o 0) (e j) = 0
      rw [moveRowFirst_zero]
      exact zeroRow _
    have words : HasACWordOrder p B (b ∘ e) := reindex_paid_trees (T:=ACWordTree) ho e
    have forks : HasACWordForkOrder q B (b ∘ e) := reindex_paid_trees fork e
    exact words.dirk_stages_of_fork_complementary_path_ring forks tri hp U off count
      (Or.inl first) forkPay verify

/-- Field form using exactly the original zero-diagonal census. -/
theorem HasACWordOrder.dirk_stages_of_fork_complementary_path_of_zero_row
    {K : Type*} [Field K] {s p q z : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ho : HasACWordOrder p A b) (fork : HasACWordForkOrder q A b)
    (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) {o : Fin s}
    (zeroRow : ∀ j, A o j = 0)
    {forwardMin reverseMin : ℕ} (forkPay : 2*p ≤ q+3*reverseMin+1)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointTailComplementaryPathCredit p z forwardMin reverseMin
      moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  ho.dirk_stages_of_fork_complementary_path_of_zero_row_ring fork ha hp
    (zeroDiagonalSites A Finset.univ)
    (fun i hi => isUnit_iff_ne_zero.mpr (fun z => hi (mem_zeroDiagonalSites_iff.mpr
      ⟨Finset.mem_univ i, z⟩))) hz zeroRow forkPay verify

end RKResearch.Certified.Graded
