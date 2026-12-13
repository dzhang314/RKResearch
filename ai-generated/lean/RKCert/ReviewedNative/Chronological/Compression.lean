module

public import RKCert.ReviewedNative.Chronological.Normalizer
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! # Chronological compression of a finite coefficient band

Scratch proof draft. No field order, distinct nodes, output nonvanishing,
RK order, or dimension-one hypothesis is involved here. The exponent
degree and the physical stage count are separate.
-/
namespace RKResearch.Certified.Graded.Chronological

open Module
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] {s d : ℕ}

/-- The finite coordinate expansion, independent of an RK tableau. -/
theorem sum_smul_single {n : ℕ} (v : Fin n → K) :
    (∑ j, v j • Pi.single j (1 : K)) = v := by
  classical
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj.symm]
  · simp

def coefficients (n : ℕ) : Module.Dual K (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun k => Module.Dual.eval K _ (Pi.single k (1 : K))

@[simp] theorem coefficients_apply {n : ℕ} (f : Module.Dual K (Fin n → K)) (i : Fin n) :
    coefficients n f i = f (Pi.single i (1 : K)) := rfl

theorem coefficients_injective (n : ℕ) : Function.Injective (coefficients (K := K) n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply LinearMap.ext
  intro v
  change f v = 0
  rw [← sum_smul_single v, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, show f (Pi.single i (1 : K)) = 0 from congrFun hf i, smul_zero]

def rowsOf {D : Type*} [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] Stages K s) : Fin s → Module.Dual K D :=
  fun i => (LinearMap.proj i).comp F

@[simp] theorem rowsOf_apply {D : Type*} [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] Stages K s) (i : Fin s) (a : D) : rowsOf F i a = F a i := rfl

theorem strict_expansion {S : Stages K s →ₗ[K] Stages K s} (strict : StrictCausal S)
    (i : Fin s) (v : Stages K s) :
    S v i = ∑ j ∈ Finset.Iio i, v j * S (Pi.single j (1 : K)) i := by
  classical
  conv_lhs => rw [← sum_smul_single v, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have ge : i ≤ j := le_of_not_gt (fun z => hj (Finset.mem_Iio.mpr z))
  have z : S (Pi.single j (1 : K)) i = 0 := by
    apply strict
    intro l hl
    exact Pi.single_eq_of_ne (ne_of_lt (hl.trans_le ge)) _
  rw [z, mul_zero]

theorem strict_row_mem_earlier {D : Type*} [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] Stages K s) {S : Stages K s →ₗ[K] Stages K s}
    (hs : StrictCausal S) (i : Fin s) :
    rowsOf (S.comp F) i ∈ earlier (K := K) (rowsOf F) i := by
  have h : rowsOf (S.comp F) i =
      ∑ j ∈ Finset.Iio i, (S (Pi.single j (1 : K)) i) • rowsOf F j := by
    ext a
    rw [rowsOf_apply, LinearMap.comp_apply, strict_expansion hs]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, rowsOf_apply, smul_eq_mul, mul_comm]
  rw [h]
  apply (earlier (K := K) (rowsOf F) i).sum_mem
  intro j hj
  apply (earlier (K := K) (rowsOf F) i).smul_mem
  exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩

/-- Original rows, their strict compressed operator, and literal row action. -/
structure RowCompression (E : Fin (d + 1) → Stages K (s + 1))
    (S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) where
  label : Fin (d + 1) ↪o Fin (s + 1)
  first : label 0 = 0
  independent : LinearIndependent K (fun i k => E k (label i))
  B : Fin (d + 1) → Fin (d + 1) → K
  strict : ∀ i j, i ≤ j → B i j = 0
  causal : ∀ i k, S (E k) (label i) = ∑ j, B i j * E k (label j)

theorem rowCompression_exists (E : Fin (d + 1) → Stages K (s + 1))
    (S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (strict : StrictCausal S)
    (sep : Function.Injective (Fintype.linearCombination K E))
    (anchor : E 0 0 ≠ 0) : Nonempty (RowCompression E S) := by
  classical
  let F := Fintype.linearCombination K E
  let f := rowsOf F
  have f_sep (a : Fin (d + 1) → K) (h : ∀ i, f i a = 0) : a = 0 :=
    (injective_iff_map_eq_zero _).mp sep a (funext h)
  let P := pivots (K := K) f
  have count : P.card = d + 1 := by
    simpa only [P, Module.finrank_fin_fun] using pivots_card f f_sep
  let lab : Fin (d + 1) ↪o Fin (s + 1) := P.orderEmbOfFin count
  have on (j : Fin (d + 1)) : lab j ∈ P := P.orderEmbOfFin_mem count j
  have onto {i : Fin (s + 1)} (hi : i ∈ P) : i ∈ Set.range lab := by
    change i ∈ Set.range (P.orderEmbOfFin count)
    rwa [Finset.range_orderEmbOfFin]
  have ready (i : Fin (s + 1)) (k : Fin (d + 1)) : f i (Pi.single k (1 : K)) = E k i := by
    change F (Pi.single k (1 : K)) i = E k i
    simp only [F, Fintype.linearCombination_apply_single, one_smul]
  have hzero : (0 : Fin (s + 1)) ∈ P := by
    apply (mem_pivots f 0).mpr
    intro h
    have e : Set.Iio (0 : Fin (s + 1)) = ∅ := by
      ext i
      simp
    rw [earlier, e, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h
    exact anchor (by rw [← ready 0 0, h]; rfl)
  have first : lab 0 = 0 := by
    obtain ⟨j, hj⟩ := onto hzero
    exact le_antisymm ((lab.monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)
  let incl (i : Fin (d + 1)) : P := ⟨lab i, on i⟩
  have li : LinearIndependent K (f ∘ lab) :=
    (pivots_independent f).comp incl (fun i j h => lab.injective (congrArg Subtype.val h))
  have ind : LinearIndependent K (fun i k => E k (lab i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    have zero : ∑ i, a i • f (lab i) = 0 := by
      apply coefficients_injective (K := K) (d + 1)
      rw [map_sum, map_zero]
      have rows (i : Fin (d + 1)) : coefficients (d + 1) (f (lab i)) =
          fun k => E k (lab i) := funext (ready (lab i))
      simpa only [map_smul, rows] using ha
    exact Fintype.linearIndependent_iff.mp li a zero j
  let L (i : Fin (d + 1)) : (Fin (d + 1) → K) →ₗ[K] Module.Dual K (Fin (d + 1) → K) :=
    Fintype.linearCombination K (fun j => if j < i then f (lab j) else 0)
  have paid (i : Fin (d + 1)) : rowsOf (S.comp F) (lab i) ∈ (L i).range := by
    have h := strict_row_mem_earlier F strict (lab i)
    change rowsOf (S.comp F) (lab i) ∈ earlier (K := K) f (lab i) at h
    rw [earlier_eq_pivot_span] at h
    apply (show Submodule.span K (f '' {j | j ∈ P ∧ j < lab i}) ≤ (L i).range from ?_) h
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨l, rfl⟩ := onto hj.1
    have lt := lab.lt_iff_lt.mp hj.2
    refine ⟨Pi.single l 1, ?_⟩
    simp [L, lt]
  choose a ha using paid
  let B (i j : Fin (d + 1)) : K := if j < i then a i j else 0
  refine ⟨⟨lab, first, ind, B, fun i j h => by simp [B, not_lt_of_ge h], ?_⟩⟩
  intro i k
  have e := LinearMap.congr_fun (ha i) (Pi.single k (1 : K))
  change (∑ j, a i j • (if j < i then f (lab j) else 0)) (Pi.single k (1 : K)) =
    S (F (Pi.single k (1 : K))) (lab i) at e
  simp only [F, Fintype.linearCombination_apply_single, one_smul] at e
  rw [← e, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < i
  · simp [B, h, ready]
  · simp [B, h]

end
end RKResearch.Certified.Graded.Chronological
