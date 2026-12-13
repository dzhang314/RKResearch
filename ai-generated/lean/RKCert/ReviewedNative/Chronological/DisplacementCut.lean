module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The left kernel of the chosen rows of 1−BT injects into the
left kernel of T from the support q of those rows after B to the
complement of the input rows p. The supported rows need not be all of p. -/
theorem displacement_cut_leftKernel_injection_of_support
    (B T : Matrix ι ι K) (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (hB : ∀ i j, p i → ¬ q j → B i j = 0) :
    ∃ f : LinearMap.ker (((1 - B * T).submatrix
             (Subtype.val : {i // p i} → ι) id).vecMulLinear) →ₗ[K]
           LinearMap.ker ((T.toBlock q (fun i => ¬ p i)).vecMulLinear),
      Function.Injective f := by
  let G := 1 - B * T
  let L := (G.submatrix (Subtype.val : {i // p i} → ι) id).vecMulLinear
  let C := (T.toBlock q (fun i => ¬ p i)).vecMulLinear
  have zeroCut : B.toBlock p (fun i => ¬ q i) = 0 := by
    ext i j
    exact hB i.val j.val i.property j.property
  have mulBlock (r : ι → Prop) :
      (B * T).toBlock p r = B.toBlock p q * T.toBlock q r := by
    rw [Matrix.toBlock_mul_eq_add p q r B T, zeroCut, Matrix.zero_mul, add_zero]
  have diagBlock : G.toBlock p p = 1 - B.toBlock p q * T.toBlock q p := by
    change (1 : Matrix ι ι K).toBlock p p - (B * T).toBlock p p = _
    rw [Matrix.toBlock_one_self, mulBlock]
  have crossBlock :
      G.toBlock p (fun i => ¬ p i) = -(B.toBlock p q * T.toBlock q (fun i => ¬ p i)) := by
    change (1 : Matrix ι ι K).toBlock p (fun i => ¬ p i) -
      (B * T).toBlock p (fun i => ¬ p i) = _
    have oneCut : (1 : Matrix ι ι K).toBlock p (fun i => ¬ p i) = 0 := by
      ext i j
      exact Matrix.one_apply_ne (fun e => j.property (e ▸ i.property))
    rw [oneCut, mulBlock, zero_sub]
  have vanish (u : LinearMap.ker L) (r : ι → Prop) :
      (u : {i // p i} → K) ᵥ* G.toBlock p r = 0 := by
    ext j
    exact congrFun (LinearMap.mem_ker.mp u.property) j.val
  have recover (u : LinearMap.ker L) :
      (((u : {i // p i} → K) ᵥ* B.toBlock p q) ᵥ* T.toBlock q p) = u.val := by
    have hz := vanish u p
    rw [diagBlock, Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul] at hz
    exact (sub_eq_zero.mp hz).symm
  let e : LinearMap.ker L →ₗ[K] LinearMap.ker C :=
    ((B.toBlock p q).vecMulLinear.comp (LinearMap.ker L).subtype).codRestrict
      (LinearMap.ker C) (fun u => by
        have hz := vanish u (fun i => ¬ p i)
        rw [crossBlock, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, neg_eq_zero] at hz
        exact LinearMap.mem_ker.mpr hz)
  refine ⟨e, ?_⟩
  intro u v h
  have hv := congrArg Subtype.val h
  change (u : {i // p i} → K) ᵥ* B.toBlock p q =
      (v : {i // p i} → K) ᵥ* B.toBlock p q at hv
  exact Subtype.ext ((recover u).symm.trans ((congrArg (· ᵥ* T.toBlock q p) hv).trans (recover v)))

/-- Rank-nullity compares the two kernel domains using their actual widths. -/
theorem displacement_cut_rank_add_card_le_prefix_rows_of_support
    (B T : Matrix ι ι K) (p q : ι → Prop) [DecidablePred p] [DecidablePred q]
    (hB : ∀ i j, p i → ¬ q j → B i j = 0) :
    (T.toBlock q (fun i => ¬ p i)).rank + Fintype.card {i // p i} ≤
      ((1 - B * T).submatrix (Subtype.val : {i // p i} → ι) id).rank +
        Fintype.card {i // q i} := by
  obtain ⟨f, hf⟩ := displacement_cut_leftKernel_injection_of_support B T p q hB
  have hk := LinearMap.finrank_le_finrank_of_injective hf
  have hl := (((1 - B * T).submatrix (Subtype.val : {i // p i} → ι) id).vecMulLinear :
    ({i // p i} → K) →ₗ[K] (ι → K)).finrank_range_add_finrank_ker
  have hr := (T.toBlock q (fun i => ¬ p i)).vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row] at hl hr
  simp only [Module.finrank_fintype_fun_eq_card] at hl hr
  omega

/-- The left kernel on the chosen rows of `1 - B * T` injects into
the left kernel of the complementary cut of `T`. Only the vanishing
prefix-to-suffix block of `B` is required. -/
theorem displacement_cut_leftKernel_injection
    (B T : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ i j, p i → ¬ p j → B i j = 0) :
    ∃ f : LinearMap.ker (((1 - B * T).submatrix
             (Subtype.val : {i // p i} → ι) id).vecMulLinear) →ₗ[K]
           LinearMap.ker ((T.toBlock p (fun i => ¬ p i)).vecMulLinear),
      Function.Injective f :=
  displacement_cut_leftKernel_injection_of_support B T p p hB

/-- If the prefix-to-suffix block of `B` vanishes, the corresponding
cut of `T` has rank at most that of the prefix rows of `1 - B * T`. -/
theorem displacement_cut_rank_le_prefix_rows
    (B T : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ i j, p i → ¬ p j → B i j = 0) :
    (T.toBlock p (fun i => ¬ p i)).rank ≤
      ((1 - B * T).submatrix (Subtype.val : {i // p i} → ι) id).rank := by
  have h := displacement_cut_rank_add_card_le_prefix_rows_of_support B T p p hB
  omega

/-- The complementary cut is also bounded by the rank of the full matrix. -/
theorem displacement_cut_rank_le
    (B T : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ i j, p i → ¬ p j → B i j = 0) :
    (T.toBlock p (fun i => ¬ p i)).rank ≤ (1 - B * T).rank :=
  (displacement_cut_rank_le_prefix_rows B T p hB).trans
    (Matrix.rank_submatrix_le _ _ _)

/-- The adjacent upper cut only needs weak lower triangularity. -/
theorem displacement_upper_cut_rank_le_of_weak {n : ℕ} (B T : Matrix (Fin n) (Fin n) K)
    (weak : ∀ i j, i < j → B i j = 0) (a : ℕ) :
    (T.submatrix
      (Subtype.val : {i : Fin n // i.val < a} → Fin n)
      (Subtype.val : {i : Fin n // a ≤ i.val} → Fin n)).rank ≤ (1 - B * T).rank := by
  have cross (i j : Fin n) (hi : i.val < a) (hj : ¬ j.val < a) : B i j = 0 := by
    apply weak i j
    change i.val < j.val
    omega
  let e : {i : Fin n // a ≤ i.val} ≃ {i : Fin n // ¬ i.val < a} :=
    Equiv.subtypeEquivRight (fun _ => Nat.not_lt.symm)
  let U := T.toBlock (fun i => i.val < a) (fun i => ¬ i.val < a)
  change (U.submatrix (Equiv.refl _) e).rank ≤ _
  rw [Matrix.rank_submatrix]
  exact displacement_cut_rank_le B T (fun i => i.val < a) cross

/-- Initial and final chronological cuts, including empty cuts. -/
theorem displacement_upper_cut_rank_le {n : ℕ} (B T : Matrix (Fin n) (Fin n) K)
    (strict : ∀ i j, i ≤ j → B i j = 0) (a : ℕ) :
    (T.submatrix
      (Subtype.val : {i : Fin n // i.val < a} → Fin n)
      (Subtype.val : {i : Fin n // a ≤ i.val} → Fin n)).rank ≤ (1 - B * T).rank :=
  displacement_upper_cut_rank_le_of_weak B T (fun i j hij => strict i j hij.le) a

private theorem card_gap_prefix {n t : ℕ} (ht : t ≤ n) :
    Fintype.card {i : Fin n // i.val < t} = t := by
  let e : Fin t ≃ {i : Fin n // i.val < t} :=
    { toFun := fun i => ⟨Fin.castLE ht i, i.isLt⟩
      invFun := fun i => ⟨i.val.val, i.property⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm

/-- Leave the actual coordinate a unused between the two tested sides.
The strict primitive loses this coordinate on the image of the prefix
kernel. The suffix is allowed to be empty when a is the last coordinate. -/
theorem displacement_gap_cut_rank_add_one_le {n : ℕ} (B T : Matrix (Fin n) (Fin n) K)
    (strict : ∀ i j, i ≤ j → B i j = 0) (a : Fin n) :
    (T.submatrix
      (Subtype.val : {i : Fin n // i.val < a.val} → Fin n)
      (Subtype.val : {i : Fin n // a.val + 1 ≤ i.val} → Fin n)).rank + 1 ≤
      (1 - B * T).rank := by
  let p : Fin n → Prop := fun i => i.val < a.val + 1
  let q : Fin n → Prop := fun i => i.val < a.val
  let G := 1 - B * T
  let U := T.toBlock q (fun i => ¬ p i)
  have hB (i j : Fin n) (hi : p i) (hj : ¬ q j) : B i j = 0 := by
    apply strict i j
    change i.val ≤ j.val
    change i.val < a.val + 1 at hi
    change ¬ j.val < a.val at hj
    omega
  have cp : Fintype.card {i // p i} = a.val+1 :=
    card_gap_prefix (Nat.succ_le_of_lt a.isLt)
  have cq : Fintype.card {i // q i} = a.val :=
    card_gap_prefix a.isLt.le
  have bal := displacement_cut_rank_add_card_le_prefix_rows_of_support B T p q hB
  rw [cp, cq] at bal
  change U.rank + (a.val+1) ≤
    (G.submatrix (Subtype.val : {i // p i} → Fin n) id).rank + a.val at bal
  have bound := Matrix.rank_submatrix_le G (Subtype.val : {i // p i} → Fin n) id
  let e : {i : Fin n // a.val+1 ≤ i.val} ≃ {i : Fin n // ¬ p i} :=
    Equiv.subtypeEquivRight (fun _ => Nat.not_lt.symm)
  change (U.submatrix (Equiv.refl _) e).rank + 1 ≤ G.rank
  rw [Matrix.rank_submatrix]
  omega

end RKResearch.Certified.Graded.Chronological
