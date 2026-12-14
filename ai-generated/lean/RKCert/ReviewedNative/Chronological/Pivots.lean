module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

/-! # Prefix-compatible coordinate frames

Scratch proof draft. The pivot set is specified by independence from the
entire preceding prefix. Taking a basis of the row space and then sorting
it is not enough: it can use a later row to express an earlier one.
-/
namespace RKResearch.Certified.Graded.Chronological

open Module
open scoped BigOperators

noncomputable section

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable {s : ℕ}

def earlier (v : Fin s → M) (i : Fin s) : Submodule K M :=
  Submodule.span K (v '' Set.Iio i)

def pivots (v : Fin s → M) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter fun i => v i ∉ earlier (K := K) v i

theorem mem_pivots (v : Fin s → M) (i : Fin s) :
    i ∈ pivots (K := K) v ↔ v i ∉ earlier (K := K) v i := by
  classical
  simp [pivots]

private theorem row_mem_pivots_through (v : Fin s → M) (i : Fin s) :
    v i ∈ Submodule.span K (v '' {j | j ∈ pivots (K := K) v ∧ j ≤ i}) := by
  classical
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    by_cases h : i ∈ pivots (K := K) v
    · exact Submodule.subset_span ⟨i, ⟨h, le_rfl⟩, rfl⟩
    · have hi : v i ∈ earlier (K := K) v i := by
        by_contra h'
        exact h ((mem_pivots v i).mpr h')
      apply (show earlier (K := K) v i ≤ _ from ?_) hi
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change j < i at hj
      have sub : {l : Fin s | l ∈ pivots (K := K) v ∧ l ≤ j} ⊆
          {l : Fin s | l ∈ pivots (K := K) v ∧ l ≤ i} :=
        fun _ hk => ⟨hk.1, hk.2.trans hj.le⟩
      exact (Submodule.span_mono (Set.image_mono sub)) (ih j hj)

theorem earlier_eq_pivot_span (v : Fin s → M) (i : Fin s) :
    earlier (K := K) v i =
      Submodule.span K (v '' {j | j ∈ pivots (K := K) v ∧ j < i}) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change j < i at hj
    have sub : {l : Fin s | l ∈ pivots (K := K) v ∧ l ≤ j} ⊆
        {l : Fin s | l ∈ pivots (K := K) v ∧ l < i} :=
      fun _ hk => ⟨hk.1, hk.2.trans_lt hj⟩
    exact (Submodule.span_mono (Set.image_mono sub)) (row_mem_pivots_through v j)
  · exact Submodule.span_mono (Set.image_mono (fun _ h => h.2))

theorem row_mem_pivot_span (v : Fin s → M) (i : Fin s) :
    v i ∈ Submodule.span K (Set.range (fun j : pivots (K := K) v => v j.val)) := by
  apply (Submodule.span_mono ?_) (row_mem_pivots_through v i)
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj.1⟩, rfl⟩

theorem pivots_independent (v : Fin s → M) :
    LinearIndependent K (fun j : pivots (K := K) v => v j.val) := by
  suffices ∀ S : Finset (Fin s), S ⊆ pivots (K := K) v → LinearIndepOn K v S from
    this _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on_max with
  | empty => exact fun _ => by simp
  | insert i S lt ih =>
    intro sub
    rw [Finset.coe_insert]
    apply (ih (Finset.subset_insert i S |>.trans sub)).insert
    exact fun h => (mem_pivots v i).mp (sub (Finset.mem_insert_self i S))
      (Submodule.span_mono (Set.image_mono (fun j hj => lt j hj)) h)

def evalAtPivots (v : Fin s → Module.Dual K M) :
    M →ₗ[K] (pivots (K := K) v → K) :=
  LinearMap.pi (fun i => v i.val)

@[simp] theorem evalAtPivots_apply (v : Fin s → Module.Dual K M)
    (x : M) (i : pivots (K := K) v) : evalAtPivots v x i = v i.val x := rfl

theorem evalAtPivots_injective (v : Fin s → Module.Dual K M)
    (sep : ∀ x, (∀ i, v i x = 0) → x = 0) :
    Function.Injective (evalAtPivots v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply sep x
  intro i
  let Z := (Module.Dual.eval K M x).ker
  have h : Submodule.span K (Set.range (fun j : pivots (K := K) v => v j.val)) ≤ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact congrFun hx j
  exact h (row_mem_pivot_span v i)

theorem pivots_card [FiniteDimensional K M] (v : Fin s → Module.Dual K M)
    (sep : ∀ x, (∀ i, v i x = 0) → x = 0) :
    (pivots (K := K) v).card = finrank K M := by
  classical
  have lo : finrank K M ≤ (pivots (K := K) v).card := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective (evalAtPivots_injective v sep)
  have hi : finrank K (Submodule.span K
      (Set.range (fun j : pivots (K := K) v => v j.val))) ≤ finrank K (Module.Dual K M) :=
    Submodule.finrank_le _
  rw [finrank_span_eq_card (pivots_independent v), Fintype.card_coe, Subspace.dual_finrank_eq] at hi
  exact hi.antisymm lo

def evalAtPivotsEquiv [FiniteDimensional K M] (v : Fin s → Module.Dual K M)
    (sep : ∀ x, (∀ i, v i x = 0) → x = 0) :
    M ≃ₗ[K] (pivots (K := K) v → K) :=
  (evalAtPivots v).linearEquivOfInjective (evalAtPivots_injective v sep)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, pivots_card v sep])

@[simp] theorem evalAtPivotsEquiv_apply [FiniteDimensional K M] (v : Fin s → Module.Dual K M)
    (sep : ∀ x, (∀ i, v i x = 0) → x = 0) (x : M) (i : pivots (K := K) v) :
    evalAtPivotsEquiv v sep x i = v i.val x := rfl

variable {N : Type*} [AddCommGroup N] [Module K N]

/-- A linear readout can remove greedy pivots, but cannot create a pivot at
an index already dependent before that readout. -/
theorem pivots_map_subset (v : Fin s → M) (f : M →ₗ[K] N) :
    pivots (K := K) (fun i => f (v i)) ⊆ pivots (K := K) v := by
  intro i hi
  apply (mem_pivots (K := K) v i).mpr
  intro h
  apply (mem_pivots (K := K) (fun j => f (v j)) i).mp hi
  unfold earlier at h ⊢
  simpa only [Set.image_image] using Submodule.apply_mem_span_image_of_mem_span f h

/-- Data from an arbitrary readout match the subspace precisely when every
observable functional annihilating the subspace also annihilates the data. -/
theorem exists_matching_iff_mem_dualCoannihilator
    (P : M →ₗ[K] N) (U : Submodule K M) (x : M) :
    (∃ u ∈ U, P u = P x) ↔
      x ∈ (P.dualMap.range ⊓ U.dualAnnihilator).dualCoannihilator := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    ← Submodule.dualAnnihilator_sup_eq, Subspace.dualAnnihilator_dualCoannihilator_eq]
  constructor
  · rintro ⟨u, hu, h⟩
    refine Submodule.mem_sup.mpr ⟨x - u, ?_, u, hu, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  · intro h
    obtain ⟨z, hz, u, hu, rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨u, hu, by rw [map_add, LinearMap.mem_ker.mp hz, zero_add]⟩

end
end RKResearch.Certified.Graded.Chronological
