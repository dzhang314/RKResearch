module

public import RKCert.ReviewedNative.ACWordOrder
public import RKCert.ReviewedNative.GradedSeparation

import RKCert.ReviewedNative.DIRKOrderSix
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Clock separation from only the reviewed A,C words -/
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree Matrix

private theorem acWord_addBush {t : FiniteRootedTree} (ht : ACWordTree t)
    (k : ℕ) : ACWordTree (t.addBush k) := by
  induction k with
  | zero => simpa only [addBush] using ht
  | succ k ih => simpa only [addBush] using ACWordTree.clock ih

private theorem acWord_clockTree (k : ℕ) : ACWordTree (clockTree k) := by
  simpa only [clockTree, bushyTree, Nat.natPred_succPNat] using
    acWord_addBush ACWordTree.leaf k

section Semiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

theorem HasACWordOrder.hasQuadratureOrder
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ} (h : HasACWordOrder p A b) :
    HasQuadratureOrder p b (nodes A) := by
  intro k hk
  have ht : ((clockTree k).order : ℕ) ≤ p := by
    rw [order_clockTree]
    exact Nat.succ_le_of_lt hk
  have e := h (clockTree k) (acWord_clockTree k) ht
  simpa only [clockTree, factorial_bushyTree, Φ_bushyTree, Nat.succPNat_coe,
    Nat.succ_sub_one, nodes] using e

private theorem probe_normTree_acWord {A : Matrix ι ι R} {b : ι → R} {p k : ℕ}
    (h : HasACWordOrder p A b) {t : FiniteRootedTree} (ht : ACWordTree t)
    (pay : k+(t.order : ℕ) ≤ p) :
    ((k+(t.order : ℕ) : ℕ) : R) * probe A b k (normTree A t) = 1 := by
  have budget : ((t.addBush k).order : ℕ) ≤ p := by
    simpa only [order_addBush, Nat.add_comm] using pay
  have raw := h (t.addBush k) (acWord_addBush ht k) budget
  have read : probe A b k (Φ t A) = b ⬝ᵥ Φ (t.addBush k) A := by
    rw [Φ_addBush]
    simp only [probe, row_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply, Pi.pow_apply, nodes]
    ac_rfl
  rw [normTree, map_smul, smul_eq_mul, read, ← mul_assoc]
  simpa only [factorial, PNat.mul_coe, Nat.cast_mul, order_addBush,
    forestFactorial_addBush, Nat.add_comm] using raw

/-- Cleared ordinary probes of a normalized A,C word at the exact grade. -/
theorem HasACWordOrder.probe_normTree {A : Matrix ι ι R} {b : ι → R} {p k : ℕ}
    (h : HasACWordOrder p A b) {t : FiniteRootedTree} (ht : ACWordTree t)
    (pay : k+(t.order : ℕ) ≤ p) :
    ((k+(t.order : ℕ) : ℕ) : R) * probe A b k (normTree A t) = 1 :=
  probe_normTree_acWord h ht pay

end Semiring

section Ring

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- Equal-grade differences of normalized A,C word columns. -/
def acWordZeroSpace (A : Matrix ι ι R) (j : ℕ) : Submodule R (ι → R) :=
  Submodule.span R {v | ∃ t u : FiniteRootedTree,
    ACWordTree t ∧ ACWordTree u ∧ t.order = u.order ∧
      (t.order : ℕ) ≤ j+1 ∧ v = normTree A t - normTree A u}

private theorem normDiff_mem_acWordZeroSpace (A : Matrix ι ι R)
    {t u : FiniteRootedTree} {j : ℕ} (ht : ACWordTree t) (hu : ACWordTree u)
    (he : t.order = u.order) (hj : (t.order : ℕ) ≤ j+1) :
    normTree A t - normTree A u ∈ acWordZeroSpace A j :=
  Submodule.subset_span ⟨t,u,ht,hu,he,hj,rfl⟩

/-- The homogeneous word remainder after using the bush of the same grade. -/
theorem normTree_sub_clockTree_mem_acWordZeroSpace (A : Matrix ι ι R)
    {t : FiniteRootedTree} (ht : ACWordTree t) {j k : ℕ}
    (grade : (t.order : ℕ) = k+1) (paid : (t.order : ℕ) ≤ j+1) :
    normTree A t - normTree A (clockTree k) ∈ acWordZeroSpace A j :=
  normDiff_mem_acWordZeroSpace A ht (acWord_clockTree k)
    (PNat.eq (grade.trans (order_clockTree k).symm)) paid

theorem acWordZeroSpace_mono (A : Matrix ι ι R) {j k : ℕ} (h : j≤k) :
    acWordZeroSpace A j ≤ acWordZeroSpace A k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hj,rfl⟩
  exact normDiff_mem_acWordZeroSpace A ht hu he (by omega)

theorem diag_acWordZeroSpace (A : Matrix ι ι R) (j : ℕ) :
    acWordZeroSpace A j ≤ (acWordZeroSpace A (j+1)).comap (diag (nodes A)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hj,rfl⟩
  change diag (nodes A) (normTree A t - normTree A u) ∈ acWordZeroSpace A (j+1)
  rw [map_sub, ← normTree_clock, ← normTree_clock]
  exact normDiff_mem_acWordZeroSpace A (ACWordTree.clock ht) (ACWordTree.clock hu)
    (by simp only [order,he]) (by simp only [order,PNat.add_coe,PNat.one_coe]; omega)

/-- One native word advance only cancels the paid source-tree order. -/
theorem mat_acWordZeroSpace_of_unit (A : Matrix ι ι R) (j : ℕ)
    (units : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ j+1 → IsUnit ((t.order : ℕ) : R)) :
    acWordZeroSpace A j ≤ (acWordZeroSpace A (j+1)).comap (mat A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hj,rfl⟩
  change mat A (normTree A t - normTree A u) ∈ acWordZeroSpace A (j+1)
  have e := normDiff_mem_acWordZeroSpace (j:=j+1) A (ACWordTree.primitive ht)
    (ACWordTree.primitive hu) (by simp only [order,he])
    (by simp only [order,PNat.add_coe,PNat.one_coe]; omega)
  rw [normTree_unary, normTree_unary, ← he, ← smul_sub, ← map_sub] at e
  have unit := units t hj
  exact ((acWordZeroSpace A (j+1)).smul_mem_iff_of_isUnit unit).mp e

/-- The normalized primitive advances the defect grade after cancelling
the common source order, paid at j+1 rather than j+2. -/
theorem mat_acWordZeroSpace {A : Matrix ι ι R} {b : ι → R} {p : ℕ}
    (h : HasACWordOrder p A b) (j : ℕ) (pay : j+1≤p) :
    acWordZeroSpace A j ≤ (acWordZeroSpace A (j+1)).comap (mat A) :=
  mat_acWordZeroSpace_of_unit A j
    (fun t ht => HasQuadratureOrder.isUnit h.hasQuadratureOrder t.order.pos (ht.trans pay))

/-- Monomial primitive defects are differences of two words of the same
order, independently of any paid order conditions. -/
theorem monomialStageDefect_mem_acWordZeroSpace (A : Matrix ι ι R) (n : ℕ) :
    monomialStageDefect A n ∈ acWordZeroSpace A (n+1) := by
  change ((n+1:ℕ):R) • mat A (fun i => (nodes A i)^n) -
      (fun i => (nodes A i)^(n+1)) ∈ acWordZeroSpace A (n+1)
  let t := clockTree n
  have e : (leaf ◂ t).order = (clockTree (n+1)).order := by
    apply PNat.eq
    simp only [t,order,PNat.add_coe,PNat.one_coe,order_clockTree]
    omega
  have ht : ((leaf ◂ t).order : ℕ) ≤ n+1+1 := by
    simp only [t,order,order_clockTree,PNat.add_coe,PNat.one_coe]
    omega
  have h := normDiff_mem_acWordZeroSpace (j:=n+1) A (ACWordTree.primitive (acWord_clockTree n))
    (acWord_clockTree (n+1)) e ht
  simpa only [t,normTree_unary,normTree_clockTree,order_clockTree] using h

private theorem acWordZeroSpace_le_zeroSpace (A : Matrix ι ι R) (j : ℕ) :
    acWordZeroSpace A j ≤ zeroSpace A j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,_,_,he,ht,rfl⟩
  exact normDiff_mem A t u he ht

private theorem probe_acWordZeroSpace {A : Matrix ι ι R} {b : ι → R} {p j k : ℕ}
    (h : HasACWordOrder p A b) (pay : k+j+1 ≤ p) :
    acWordZeroSpace A j ≤ (probe A b k).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,ht,hu,he,hj,rfl⟩
  change probe A b k (normTree A t - normTree A u) = 0
  rw [map_sub, sub_eq_zero]
  have pt : k+(t.order : ℕ) ≤ p := by omega
  have pu : k+(u.order : ℕ) ≤ p := by rw [← he]; exact pt
  have et := probe_normTree_acWord h ht pt
  have eu := probe_normTree_acWord h hu pu
  rw [← he] at eu
  exact (IsUnit.of_mul_eq_one _ et).mul_left_cancel (et.trans eu.symm)

/-- A paid ordinary probe annihilates the homogeneous word defects. -/
theorem HasACWordOrder.zeroSpace_le_probe_ker {A : Matrix ι ι R} {b : ι → R} {p j k : ℕ}
    (h : HasACWordOrder p A b) (pay : k+j+1 ≤ p) :
    acWordZeroSpace A j ≤ (probe A b k).ker :=
  probe_acWordZeroSpace h pay

/-- A zero physical row annihilates word defects independently of order. -/
theorem acWordZeroSpace_at_zero_row {A : Matrix ι ι R} {o : ι}
    (hr : ∀ i, A o i = 0) (j : ℕ) : acWordZeroSpace A j ≤ (LinearMap.proj o).ker :=
  (acWordZeroSpace_le_zeroSpace A j).trans (zeroSpace_at_zero_row hr j)

end Ring

/-- A physical zero row saves one moment even when only A,C words are paid. -/
theorem coeff_separated_acWord_zero_row
    {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {p d j : ℕ} {o : ι}
    (h : HasACWordOrder p A b) (hr : ∀ i, A o i = 0)
    (momentPay : 2*d ≤ p) (defectPay : j+d ≤ p)
    (a : Fin (d+1) → K) (ha : coeffEval A d a ∈ acWordZeroSpace A j) :
    a = 0 :=
  coeff_separated_of_anchored_probes h.hasQuadratureOrder momentPay
    (coeffEval_at_zero_row hr d)
    (fun _ hv => zeroSpace_at_zero_row hr j (acWordZeroSpace_le_zeroSpace A j hv))
    (fun i => probe_acWordZeroSpace (j := j) (k := i.val) h
      (by have hi := i.isLt; omega)) a ha

/-- Word order pays one new forward defect direction at each lower
triangular step from grade two, retaining the actual initial rank. -/
theorem dirk_acWord_forward_rank {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : ∀ ⦃i j : Fin s⦄, i < j → A i j = 0)
    (h : HasACWordOrder p A b) {q : ℕ} (hq : 2≤q) (pay : q≤p) :
    (q-2)+Module.finrank K (acWordZeroSpace A 2) ≤ Module.finrank K (acWordZeroSpace A q) :=
  RKCert.ReviewedNative.RankFlags.finrank_gain_of_steps (acWordZeroSpace A) hq
    (fun j hj jq => dirk_forward_lt_succ_of_paid_probe ha h.hasQuadratureOrder (by omega)
      (acWordZeroSpace_mono A (Nat.le_succ j)) (mat_acWordZeroSpace h j (by omega))
      (diag_acWordZeroSpace A j)
      (acWordZeroSpace_mono A (by omega : 2≤j+1) (monomialStageDefect_mem_acWordZeroSpace A 1))
      (acWordZeroSpace_mono A (by omega : 3≤j+1) (monomialStageDefect_mem_acWordZeroSpace A 2))
      (probe_acWordZeroSpace (j:=j) (k:=0) h (by omega)))

end RKResearch.Certified.Graded
