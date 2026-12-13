module

public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The left kernel on the chosen rows of `1 - B * T` injects into
the left kernel of the complementary cut of `T`. Only the vanishing
prefix-to-suffix block of `B` is required. -/
theorem displacement_cut_leftKernel_injection
    (B T : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ i j, p i → ¬ p j → B i j = 0) :
    ∃ f : LinearMap.ker (((1 - B * T).submatrix
             (Subtype.val : {i // p i} → ι) id).vecMulLinear) →ₗ[K]
           LinearMap.ker ((T.toBlock p (fun i => ¬ p i)).vecMulLinear),
      Function.Injective f := by
  let G := 1 - B * T
  let L := (G.submatrix (Subtype.val : {i // p i} → ι) id).vecMulLinear
  let C := (T.toBlock p (fun i => ¬ p i)).vecMulLinear
  have zeroCut : B.toBlock p (fun i => ¬ p i) = 0 := by
    ext i j
    exact hB i.val j.val i.property j.property
  have mulBlock (r : ι → Prop) :
      (B * T).toBlock p r = B.toBlock p p * T.toBlock p r := by
    rw [Matrix.toBlock_mul_eq_add p p r B T, zeroCut, Matrix.zero_mul, add_zero]
  have diagBlock : G.toBlock p p = 1 - B.toBlock p p * T.toBlock p p := by
    change (1 : Matrix ι ι K).toBlock p p - (B * T).toBlock p p = _
    rw [Matrix.toBlock_one_self, mulBlock]
  have crossBlock :
      G.toBlock p (fun i => ¬ p i) = -(B.toBlock p p * T.toBlock p (fun i => ¬ p i)) := by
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
      (((u : {i // p i} → K) ᵥ* B.toBlock p p) ᵥ* T.toBlock p p) = u.val := by
    have hz := vanish u p
    rw [diagBlock, Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul] at hz
    exact (sub_eq_zero.mp hz).symm
  let e : LinearMap.ker L →ₗ[K] LinearMap.ker C :=
    ((B.toBlock p p).vecMulLinear.comp (LinearMap.ker L).subtype).codRestrict
      (LinearMap.ker C) (fun u => by
        have hz := vanish u (fun i => ¬ p i)
        rw [crossBlock, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, neg_eq_zero] at hz
        exact LinearMap.mem_ker.mpr hz)
  refine ⟨e, ?_⟩
  intro u v h
  have hv := congrArg Subtype.val h
  change (u : {i // p i} → K) ᵥ* B.toBlock p p =
      (v : {i // p i} → K) ᵥ* B.toBlock p p at hv
  exact Subtype.ext ((recover u).symm.trans ((congrArg (· ᵥ* T.toBlock p p) hv).trans (recover v)))

/-- If the prefix-to-suffix block of `B` vanishes, the corresponding
cut of `T` has rank at most that of the prefix rows of `1 - B * T`. -/
theorem displacement_cut_rank_le_prefix_rows
    (B T : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ i j, p i → ¬ p j → B i j = 0) :
    (T.toBlock p (fun i => ¬ p i)).rank ≤
      ((1 - B * T).submatrix (Subtype.val : {i // p i} → ι) id).rank := by
  obtain ⟨f, hf⟩ := displacement_cut_leftKernel_injection B T p hB
  have hk := LinearMap.finrank_le_finrank_of_injective hf
  have hl := (((1 - B * T).submatrix (Subtype.val : {i // p i} → ι) id).vecMulLinear :
    ({i // p i} → K) →ₗ[K] (ι → K)).finrank_range_add_finrank_ker
  have hr := (T.toBlock p (fun i => ¬ p i)).vecMulLinear.finrank_range_add_finrank_ker
  rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row] at hl hr
  omega

/-- The complementary cut is also bounded by the rank of the full matrix. -/
theorem displacement_cut_rank_le
    (B T : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ i j, p i → ¬ p j → B i j = 0) :
    (T.toBlock p (fun i => ¬ p i)).rank ≤ (1 - B * T).rank :=
  (displacement_cut_rank_le_prefix_rows B T p hB).trans
    (Matrix.rank_submatrix_le _ _ _)

/-- Initial and final chronological cuts, including empty cuts. -/
theorem displacement_upper_cut_rank_le {n : ℕ} (B T : Matrix (Fin n) (Fin n) K)
    (strict : ∀ i j, i ≤ j → B i j = 0) (a : ℕ) :
    (T.submatrix
      (Subtype.val : {i : Fin n // i.val < a} → Fin n)
      (Subtype.val : {i : Fin n // a ≤ i.val} → Fin n)).rank ≤ (1 - B * T).rank := by
  have cross (i j : Fin n) (hi : i.val < a) (hj : ¬ j.val < a) : B i j = 0 := by
    apply strict i j
    change i.val ≤ j.val
    omega
  let e : {i : Fin n // a ≤ i.val} ≃ {i : Fin n // ¬ i.val < a} :=
    Equiv.subtypeEquivRight (fun _ => Nat.not_lt.symm)
  let U := T.toBlock (fun i => i.val < a) (fun i => ¬ i.val < a)
  change (U.submatrix (Equiv.refl _) e).rank ≤ _
  rw [Matrix.rank_submatrix]
  exact displacement_cut_rank_le B T (fun i => i.val < a) cross

end RKResearch.Certified.Graded.Chronological
