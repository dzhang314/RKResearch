module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.DivisionRing

@[expose] public section

/-! # Completing independent rows with a specified spanning family -/

namespace RKResearch.Certified.MatrixRowCompletion

open scoped Matrix
open Module

private theorem mulVec_injective_of_span_rows {K m n : Type*}
    [Field K] [Fintype m] [Fintype n] (A : Matrix m n K)
    (spanRows : Submodule.span K (Set.range A.row) = ⊤) :
    Function.Injective A.mulVec := by
  classical
  have surj : Function.Surjective A.vecMulLinear :=
    LinearMap.range_eq_top.mp ((range_vecMulLinear A).trans spanRows)
  intro x y same
  funext j
  obtain ⟨u, hu⟩ := surj (Pi.single j 1)
  have read := congrArg (fun v => u ⬝ᵥ v) same
  change u ᵥ* A = Pi.single j 1 at hu
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, hu, single_dotProduct, single_dotProduct,
    one_mul, one_mul] at read
  exact read

/-- Exactly the missing number of rows of a spanning family completes
independent rows. The choices are made in the quotient by the old rows,
so no compatible pivot selections for separate matrices are needed. -/
theorem exists_mulVec_injective_completion {K σ : Type*} [Field K] {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) K) (grid : σ → Fin d → K)
    (independent : LinearIndependent K A.row)
    (gridSpan : Submodule.span K (Set.range grid) = ⊤) :
    ∃ f : Fin (d-r) → σ,
      Function.Injective (Matrix.of (Sum.elim A (grid ∘ f))).mulVec := by
  classical
  let W : Submodule K (Fin d → K) := Submodule.span K (Set.range A.row)
  have dimW : finrank K W = r := (finrank_span_eq_card independent).trans (Fintype.card_fin r)
  have dimQ : finrank K ((Fin d → K) ⧸ W) = d-r := by
    rw [Submodule.finrank_quotient, dimW, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have gridQ : Submodule.span K (Set.range (W.mkQ ∘ grid)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, gridSpan, Submodule.map_mkQ_eq_top, sup_top_eq]
  have dims : finrank K (Submodule.span K (Set.range (W.mkQ ∘ grid))) = d-r := by
    rw [gridQ, finrank_top, dimQ]
  have select : ∃ rows : Fin (d-r) → (Fin d → K) ⧸ W,
      (∀ i, rows i ∈ Set.range (W.mkQ ∘ grid)) ∧ Submodule.span K (Set.range rows) = ⊤ := by
    rw [← dims]
    obtain ⟨rows, belongs, spanRows, _⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq K (Set.range (W.mkQ ∘ grid))
    exact ⟨rows, belongs, spanRows.trans gridQ⟩
  obtain ⟨rows, belongs, spanRows⟩ := select
  choose f hf using belongs
  let B := Matrix.of (Sum.elim A (grid ∘ f))
  let W' := Submodule.span K (Set.range B.row)
  have old : W ≤ W' := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have new : Submodule.span K (Set.range rows) ≤ Submodule.map W.mkQ W' :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩
      exact ⟨grid (f i), Submodule.subset_span ⟨Sum.inr i, rfl⟩, hf i⟩
  have mapTop : Submodule.map W.mkQ W' = ⊤ := top_unique (spanRows ▸ new)
  have supTop : W ⊔ W' = ⊤ := (Submodule.map_mkQ_eq_top W W').mp mapTop
  rw [sup_eq_right.mpr old] at supTop
  exact ⟨f, mulVec_injective_of_span_rows B supTop⟩

end RKResearch.Certified.MatrixRowCompletion
