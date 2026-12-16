module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Rank changes on adjoining actual monomial evaluation rows -/

namespace RKResearch.Certified.MatrixEvaluationRank

open Module

/-- The row of polynomial coefficient evaluations at one clock. -/
def evalRow {R : Type*} [Semiring R] (d : ℕ) (clock : R) : Fin d → R :=
  fun j => clock ^ j.val

/-- Retain all original rows and append the indicated evaluations. -/
def evalStack {R m σ : Type*} [Semiring R] {d : ℕ}
    (M : Matrix m (Fin d) R) (clock : σ → R) : Matrix (m ⊕ σ) (Fin d) R :=
  Matrix.of (Sum.elim M.row (evalRow d ∘ clock))

theorem evalStack_map {R S m σ : Type*} [Semiring R] [Semiring S] {d : ℕ}
    (f : R →+* S) (M : Matrix m (Fin d) R) (clock : σ → R) :
    (evalStack M clock).map f = evalStack (M.map f) (f ∘ clock) := by
  ext i j
  cases i with
  | inl i => rfl
  | inr i => exact map_pow f _ _

variable {K m : Type*} [Field K] [Fintype m] {d k : ℕ}

omit [Fintype m] in
private theorem rowSpan_evalStack_snoc (M : Matrix m (Fin d) K) (clock : Fin k → K) (c : K) :
    Submodule.span K (Set.range (evalStack M (Fin.snoc clock c)).row) =
      Submodule.span K (Set.range (evalStack M clock).row) ⊔ Submodule.span K {evalRow d c} := by
  have row (x : Fin (k+1)) :
      (evalRow d ∘ Fin.snoc clock c) x = Fin.snoc (α:=fun _ => Fin d → K) (evalRow d ∘ clock) (evalRow d c) x := by
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [Function.comp_apply]
    · simp [Function.comp_apply]
  change Submodule.span K (Set.range (Sum.elim M.row (evalRow d ∘ Fin.snoc clock c))) =
    Submodule.span K (Set.range (Sum.elim M.row (evalRow d ∘ clock))) ⊔ Submodule.span K {evalRow d c}
  rw [funext row, Set.Sum.elim_range, Fin.range_snoc, Set.Sum.elim_range, ← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem rank_evalStack_snoc_mono (M : Matrix m (Fin d) K) (clock : Fin k → K) (c : K) :
    (evalStack M clock).rank ≤ (evalStack M (Fin.snoc clock c)).rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, rowSpan_evalStack_snoc]
  exact Submodule.finrank_mono le_sup_left

/-- Each evaluation outside the current row span repairs exactly one
rank. Repeated, or otherwise redundant, evaluations are harmless. -/
theorem rank_evalStack_snoc_of_notMem (M : Matrix m (Fin d) K) (clock : Fin k → K) (c : K)
    (outside : evalRow d c ∉ Submodule.span K (Set.range (evalStack M clock).row)) :
    (evalStack M (Fin.snoc clock c)).rank = (evalStack M clock).rank+1 := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, rowSpan_evalStack_snoc]
  exact Submodule.finrank_sup_span_singleton outside

theorem rank_evalStack_empty (M : Matrix m (Fin d) K) (clock : Fin 0 → K) :
    (evalStack M clock).rank = M.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  change finrank K (Submodule.span K (Set.range (Sum.elim M.row (evalRow d ∘ clock)))) =
    finrank K (Submodule.span K (Set.range M.row))
  have empty : Set.range (evalRow d ∘ clock) = ∅ := by
    ext v
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i,_⟩
    exact i.elim0
  rw [Set.Sum.elim_range, empty, Set.union_empty]

/-- An integer grid or progression with d distinct clocks spans all
d monomial rows, using the same Vandermonde theorem in each field. -/
theorem span_evalRow_eq_top (grid : Fin d → K) (distinct : Function.Injective grid) :
    Submodule.span K (Set.range (evalRow d ∘ grid)) = ⊤ := by
  let V := Matrix.vandermonde grid
  have unit : IsUnit V :=
    (Matrix.isUnit_iff_isUnit_det V).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct))
  exact (range_vecMulLinear V).symm.trans
    (LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr unit))

theorem exists_evalRow_notMem (grid : Fin d → K) (distinct : Function.Injective grid)
    (P : Submodule K (Fin d → K)) (low : finrank K P < d) :
    ∃ i, evalRow d (grid i) ∉ P := by
  classical
  by_contra bad
  have all : Set.range (evalRow d ∘ grid) ⊆ P := by
    rintro _ ⟨i,rfl⟩
    by_contra outside
    exact bad ⟨i,outside⟩
  have top : P=⊤ := top_unique (span_evalRow_eq_top grid distinct ▸ Submodule.span_le.mpr all)
  rw [top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at low
  exact Nat.lt_irrefl d low

theorem independent_rows_of_rank_height (A : Matrix m (Fin d) K)
    (full : A.rank = Fintype.card m) : LinearIndependent K A.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row]
  exact full.symm

omit [Fintype m] in
theorem mulVec_injective_of_rank_width (A : Matrix m (Fin d) K) (full : A.rank=d) :
    Function.Injective A.mulVec := by
  have ker : LinearMap.ker A.mulVecLin = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have balance := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + _ = _ at balance
    rw [full, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at balance
    omega
  exact LinearMap.ker_eq_bot.mp ker

end RKResearch.Certified.MatrixEvaluationRank
