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

/-- A weakly causal map preserves every closed zero prefix. -/
def WeakCausal (T : Stages K s →ₗ[K] Stages K s) : Prop :=
  ∀ i v, (∀ j, j ≤ i → v j = 0) → T v i = 0

theorem normalize_comp_weak (U : Submodule K (Stages K s)) {T : Stages K s →ₗ[K] Stages K s}
    (weak : WeakCausal T) : WeakCausal ((normalize U).comp T) := by
  intro i v h
  apply normalize_prefix_zero
  intro j hj
  exact weak j v (fun l hl => h l (hl.trans hj))

/-- Greedy chronological compression without a prescribed first physical row.
The diagonal is the original diagonal restricted to the selected labels. -/
structure WeakRowCompression (E : Fin (d + 1) → Stages K (s + 1))
    (S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) where
  label : Fin (d + 1) ↪o Fin (s + 1)
  labels : Set.range label = ↑(pivots (K := K) (rowsOf (Fintype.linearCombination K E)))
  independent : LinearIndependent K (fun i k => E k (label i))
  B : Fin (d + 1) → Fin (d + 1) → K
  weak : ∀ i j, i < j → B i j = 0
  diagonal : ∀ i, B i i = S (Pi.single (label i) (1 : K)) (label i)
  causal : ∀ i k, S (E k) (label i) = ∑ j, B i j * E k (label j)

private theorem strictCausal_diagonal_zero {S : Stages K s →ₗ[K] Stages K s}
    (strict : StrictCausal S) (i : Fin s) : S (Pi.single i (1 : K)) i = 0 := by
  apply strict
  intro j hj
  exact Pi.single_eq_of_ne (ne_of_lt hj) _

/-- The strict greedy factorization itself never needs a nonzero first row. -/
private theorem rowCompression_exists_core (E : Fin (d + 1) → Stages K (s + 1))
    (S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (strict : StrictCausal S)
    (sep : Function.Injective (Fintype.linearCombination K E)) :
    Nonempty (WeakRowCompression E S) := by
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
  refine ⟨⟨lab, P.range_orderEmbOfFin count, ind, B,
    fun i j h => by simp [B, not_lt_of_ge h.le], ?_, ?_⟩⟩
  · intro i
    simp [B, strictCausal_diagonal_zero strict]
  · intro i k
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

/-- The greedy labels retain a nonzero zeroth row, irrespective of the diagonal. -/
theorem WeakRowCompression.first_of_anchor {E : Fin (d + 1) → Stages K (s + 1)}
    {S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)}
    (L : WeakRowCompression E S) (anchor : E 0 0 ≠ 0) : L.label 0 = 0 := by
  classical
  let F := Fintype.linearCombination K E
  let f := rowsOf F
  have hzero : (0 : Fin (s + 1)) ∈ pivots (K := K) f := by
    apply (mem_pivots f 0).mpr
    intro h
    have e : Set.Iio (0 : Fin (s + 1)) = ∅ := by
      ext i
      simp
    rw [earlier, e, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h
    have eval := LinearMap.congr_fun h (Pi.single (0 : Fin (d + 1)) (1 : K))
    change F (Pi.single (0 : Fin (d + 1)) (1 : K)) 0 = 0 at eval
    apply anchor
    simpa only [F, Fintype.linearCombination_apply_single, one_smul] using eval
  have inRange : (0 : Fin (s + 1)) ∈ Set.range L.label := by
    rw [L.labels]
    exact hzero
  obtain ⟨j, hj⟩ := inRange
  exact le_antisymm ((L.label.monotone (Fin.zero_le j)).trans_eq hj) (Fin.zero_le _)

theorem WeakRowCompression.strict_of_strict {E : Fin (d + 1) → Stages K (s + 1)}
    {S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)}
    (L : WeakRowCompression E S) (strict : StrictCausal S) :
    ∀ i j, i ≤ j → L.B i j = 0 := by
  intro i j hij
  rcases hij.lt_or_eq with h | rfl
  · exact L.weak i j h
  · exact (L.diagonal i).trans (strictCausal_diagonal_zero strict _)

theorem rowCompression_exists (E : Fin (d + 1) → Stages K (s + 1))
    (S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (strict : StrictCausal S)
    (sep : Function.Injective (Fintype.linearCombination K E))
    (anchor : E 0 0 ≠ 0) : Nonempty (RowCompression E S) := by
  classical
  obtain ⟨L⟩ := rowCompression_exists_core E S strict sep
  exact ⟨⟨L.label, L.first_of_anchor anchor, L.independent, L.B,
    L.strict_of_strict strict, L.causal⟩⟩

/-- Subtract the physical diagonal, apply the strict factorization, and
then restore the same diagonal at the retained labels. -/
theorem weakRowCompression_exists (E : Fin (d + 1) → Stages K (s + 1))
    (S : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal S)
    (sep : Function.Injective (Fintype.linearCombination K E)) :
    Nonempty (WeakRowCompression E S) := by
  classical
  let gamma (i : Fin (s + 1)) := S (Pi.single i (1 : K)) i
  let S₀ := S - LinearMap.mulLeft K gamma
  have strict : StrictCausal S₀ := by
    intro i v h
    let w := v - v i • Pi.single i (1 : K)
    have wz (j : Fin (s + 1)) (hj : j ≤ i) : w j = 0 := by
      rcases hj.lt_or_eq with hj | rfl
      · simp [w, h j hj, Pi.single_eq_of_ne (ne_of_lt hj)]
      · simp [w]
    have z : S v i - v i * gamma i = 0 := by
      simpa only [w, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gamma]
        using weak i w wz
    change S v i - gamma i * v i = 0
    rwa [mul_comm (gamma i) (v i)]
  obtain ⟨L⟩ := rowCompression_exists_core E S₀ strict sep
  let B (i j : Fin (d + 1)) := L.B i j + if j = i then gamma (L.label i) else 0
  refine ⟨⟨L.label, L.labels, L.independent, B, ?_, ?_, ?_⟩⟩
  · intro i j h
    simp [B, L.weak i j h, ne_of_gt h]
  · intro i
    simp [B, (L.diagonal i).trans (strictCausal_diagonal_zero strict _), gamma]
  · intro i k
    have old := L.causal i k
    change S (E k) (L.label i) - gamma (L.label i) * E k (L.label i) =
      ∑ j, L.B i j * E k (L.label j) at old
    have diagSum : (∑ j : Fin (d + 1), (if j = i then gamma (L.label i) else 0) *
        E k (L.label j)) = gamma (L.label i) * E k (L.label i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hn
        simp [hn]
      · simp
    simp only [B, add_mul, Finset.sum_add_distrib, diagSum, ← old, sub_add_cancel]

end
end RKResearch.Certified.Graded.Chronological
