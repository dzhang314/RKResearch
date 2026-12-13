module

public import RKCert.ReviewedNative.ACWordSeparation

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The order-free filtration of actual A,C word columns -/
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree

section Semiring
variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Raw word columns of degree at most j, before any normalization. -/
def acWordSpace (A : Matrix ι ι R) (j : ℕ) : Submodule R (ι → R) :=
  Submodule.span R {v | ∃ t : FiniteRootedTree,
    ACWordTree t ∧ (t.order : ℕ) ≤ j+1 ∧ v = Φ t A}

theorem Φ_mem_acWordSpace (A : Matrix ι ι R) {t : FiniteRootedTree} {j : ℕ}
    (ht : ACWordTree t) (hj : (t.order : ℕ) ≤ j+1) : Φ t A ∈ acWordSpace A j :=
  Submodule.subset_span ⟨t,ht,hj,rfl⟩

theorem acWordSpace_mono (A : Matrix ι ι R) {j k : ℕ} (h : j≤k) :
    acWordSpace A j ≤ acWordSpace A k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,hj,rfl⟩
  exact Φ_mem_acWordSpace A ht (by omega)

theorem mat_acWordSpace (A : Matrix ι ι R) (j : ℕ) :
    acWordSpace A j ≤ (acWordSpace A (j+1)).comap (mat A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,hj,rfl⟩
  change mat A (Φ t A) ∈ acWordSpace A (j+1)
  have e : mat A (Φ t A) = Φ (leaf ◂ t) A := by simp
  rw [e]
  exact Φ_mem_acWordSpace A (ACWordTree.primitive ht)
    (by simp only [order, PNat.add_coe, PNat.one_coe]; omega)

theorem diag_acWordSpace (A : Matrix ι ι R) (j : ℕ) :
    acWordSpace A j ≤ (acWordSpace A (j+1)).comap (diag (nodes A)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,hj,rfl⟩
  change diag (nodes A) (Φ t A) ∈ acWordSpace A (j+1)
  have e : diag (nodes A) (Φ t A) = Φ (t ◂ leaf) A := by
    ext i
    simp [mul_comm]
  rw [e]
  exact Φ_mem_acWordSpace A (ACWordTree.clock ht)
    (by simp only [order, PNat.add_coe, PNat.one_coe]; omega)

end Semiring

/-- The reflected clock also advances by at most one grade, without order. -/
theorem one_sub_diag_acWordSpace {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (j : ℕ) :
    acWordSpace A j ≤ (acWordSpace A (j+1)).comap (diag (1 - nodes A)) := by
  intro v hv
  change diag (1 - nodes A) v ∈ acWordSpace A (j+1)
  have e : diag (1 - nodes A) v = v - diag (nodes A) v := by
    ext i
    simp [sub_mul]
  rw [e]
  exact (acWordSpace A (j+1)).sub_mem (acWordSpace_mono A (Nat.le_succ _) hv)
    (diag_acWordSpace A j hv)

end RKResearch.Certified.Graded
