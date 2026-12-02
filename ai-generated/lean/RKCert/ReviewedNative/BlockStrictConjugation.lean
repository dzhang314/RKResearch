module

public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! Only the strictly descending part of a common-diagonal stage
matrix has to be transported. Block changes preserve its zeros in both
directions, even if different blocks have labels at the same height. -/
namespace RKResearch.Certified.BlockStrictConjugation
open scoped Matrix BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]

def block (h : ι→Nat) (M : Matrix ι ι R) : Prop := ∀ i j,h i≠h j→M i j=0

def strict (h : ι→Nat) (M : Matrix ι ι R) : Prop := ∀ i j,h i≤h j→M i j=0

theorem block_strict (h : ι→Nat) (E N : Matrix ι ι R) (eb : block h E) (sn : strict h N) :
    strict h (E*N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  change E i k * N k j=0
  by_cases eq : h i=h k
  · rw [sn k j (eq ▸ hij),mul_zero]
  · rw [eb i k eq,zero_mul]

theorem strict_block (h : ι→Nat) (N I : Matrix ι ι R) (sn : strict h N) (ib : block h I) :
    strict h (N*I) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  change N i k * I k j=0
  by_cases eq : h k=h j
  · rw [sn i k (eq.symm ▸ hij),zero_mul]
  · rw [ib k j eq,mul_zero]

variable [DecidableEq ι]

def tableau (g : R) (E N I : Matrix ι ι R) : Matrix ι ι R := g • (1 : Matrix ι ι R)+E*N*I

theorem tableau_diagonal (h : ι→Nat) (g : R) (E N I : Matrix ι ι R)
    (he : block h E) (hn : strict h N) (hi : block h I) (i : ι) : tableau g E N I i i=g := by
  have z := strict_block h (E*N) I (block_strict h E N he hn) hi i i le_rfl
  simp [tableau,z]

theorem tableau_above (h : ι→Nat) (g : R) (E N I : Matrix ι ι R)
    (he : block h E) (hn : strict h N) (hb : block h I) {i j : ι} (ne : i≠j) (hij : h i≤h j) :
    tableau g E N I i j=0 := by
  have z := strict_block h (E*N) I (block_strict h E N he hn) hb i j hij
  simp [tableau,z,ne]

end RKResearch.Certified.BlockStrictConjugation
