module

public import RKCert.ReviewedNative.Chronological.RationalClockGrowth

public section

/-! # Extend the regular errors of a normalized rational transfer

Two columns of errors in the kernel of the same constant read are
regular as soon as their detecting head is regular. The physical
diagonal and primitive then give the hypotheses of the clock cap. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix
open scoped BigOperators

variable {K ι α κ β : Type*} [Field K] [Fintype ι] [Fintype α] [Fintype κ] [Fintype β]

private theorem regular_mul {f g : RatFunc K} (hf : f.intDegree ≤ 0)
    (hg : g.intDegree ≤ 0) : (f*g).intDegree ≤ 0 := by
  by_cases h : f = 0 ∨ g = 0
  · rcases h with h | h <;> simp [h]
  push Not at h
  rw [RatFunc.intDegree_mul h.1 h.2]
  exact add_nonpos hf hg

/-- Shift a rational row by one parameter step, then multiply by
the same right transfer matrix. -/
@[expose] noncomputable def rationalRowShift (G : Matrix β β (RatFunc K)) :
    (β → RatFunc K) →ₗ[K] (β → RatFunc K) where
  toFun v := (parameterShift (1:K) ∘ v) ᵥ* G
  map_add' v w := by
    change ((parameterShift (1:K) ∘ (v+w)) ᵥ* G) =
      (parameterShift (1:K) ∘ v) ᵥ* G + (parameterShift (1:K) ∘ w) ᵥ* G
    rw [show parameterShift (1:K) ∘ (v+w) =
      (parameterShift (1:K) ∘ v) + (parameterShift (1:K) ∘ w) from
      funext fun j => map_add _ (v j) (w j), add_vecMul]
  map_smul' a v := by
    change (parameterShift (1:K) ∘ (a • v)) ᵥ* G = a • ((parameterShift (1:K) ∘ v) ᵥ* G)
    rw [show parameterShift (1:K) ∘ (a • v) =
      a • (parameterShift (1:K) ∘ v) from ?_, smul_vecMul]
    funext j
    simp only [Function.comp_apply, Pi.smul_apply]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]

@[simp] theorem rationalRowShift_apply (G : Matrix β β (RatFunc K)) (v : β → RatFunc K) :
    rationalRowShift G v = (parameterShift (1:K) ∘ v) ᵥ* G := rfl

theorem rationalRowShift_smul (G : Matrix β β (RatFunc K))
    (a : RatFunc K) (v : β → RatFunc K) :
    rationalRowShift G (a • v) = parameterShift (1:K) a • rationalRowShift G v := by
  simp only [rationalRowShift_apply]
  rw [show parameterShift (1:K) ∘ (a • v) =
    parameterShift (1:K) a • (parameterShift (1:K) ∘ v) from
    funext fun j => map_mul _ a (v j), smul_vecMul]

theorem rationalRowShift_regular (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree ≤ 0)
    (v : β → RatFunc K) (hv : v ∈ regularRationalRows K β) :
    rationalRowShift G v ∈ regularRationalRows K β := by
  have sum : rationalRowShift G v = ∑ k, fun j => parameterShift (1:K) (v k) * G k j := by
    funext j
    simp only [rationalRowShift_apply, Matrix.vecMul, dotProduct, Finset.sum_apply, Function.comp_apply]
  rw [sum]
  refine (regularRationalRows K β).sum_mem (fun k _ => (mem_regularRationalRows _).mpr fun j => ?_)
  exact regular_mul (by rw [parameterShift_intDegree]; exact (mem_regularRationalRows _).mp hv k)
    (regG k j)

omit [Fintype κ] in
/-- A constant matrix read of a column, in the ground-field scalar action. -/
theorem rationalRead_apply_sum (A : Matrix κ ι K) (v : ι → RatFunc K) (i : κ) :
    rationalRead A v i = ∑ j, A i j • v j := by
  simp only [rationalRead, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Algebra.smul_def]

/-- A diagonal read is literal clock multiplication after base change. -/
theorem rationalRead_diagonal_apply [DecidableEq ι] (x : ι → K)
    (v : ι → RatFunc K) (i : ι) :
    rationalRead (diagonal x) v i = x i • v i := by
  rw [rationalRead_apply_sum]
  simp [Matrix.diagonal_apply]

omit [Fintype β] in
/-- A rational column in a constant kernel cannot hide growth from
a head read jointly detecting that kernel. -/
theorem rationalKernel_regular_of_literal_read
    (Q : Matrix κ ι K) (h : α → ι)
    (detect : ∀ w ∈ Q.mulVecLin.ker, (∀ i, w (h i) = 0) → w = 0)
    (v : ι → RatFunc K) (zero : rationalRead Q v = 0)
    (reg : ∀ i, (v (h i)).intDegree ≤ 0) :
    ∀ i, (v i).intDegree ≤ 0 := by
  classical
  let R := LinearMap.funLeft K K h
  let P := R.toMatrix'
  have rP : P.mulVecLin = R := LinearMap.ext fun w => LinearMap.toMatrix'_mulVec R w
  have joint : Disjoint Q.mulVecLin.ker P.mulVecLin.ker := by
    rw [rP]
    exact Submodule.disjoint_def.mpr fun w hw hr => detect w hw
      (fun i => congrFun (LinearMap.mem_ker.mp hr) i)
  have row (i : α) : rationalRead P v i = v (h i) := by
    rw [rationalRead_apply_sum]
    change ∑ j, (Pi.single j 1 : ι → K) (h i) • v j = _
    rw [Finset.sum_eq_single (h i)]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne.symm, zero_smul]
    · simp
  have pen : v ∈ rationalPencilKernel (0 : Matrix κ ι K) Q 0 := by
    rw [mem_rationalPencilKernel, rationalRead_zero, LinearMap.zero_apply, zero, smul_zero]
  exact rationalPencil_intDegree_le_of_read _ Q P joint 0 v pen le_rfl (by simpa only [row] using reg)

/-- The two actual rational transfer errors extend regularly from
a causally closed, detecting head to the whole physical prefix.
Consequently each nonzero-clock row grows at most quadratically.
The primitive error is scaled by X⁻¹ before testing regularity. -/
theorem rationalTransfer_errors_and_clock_cap [DecidableEq ι]
    (Q : Matrix κ ι K) (B : Matrix ι ι K) (x : ι → K) (h : α → ι)
    (detect : ∀ w ∈ Q.mulVecLin.ker, (∀ i, w (h i) = 0) → w = 0)
    (causal : ∀ i j, j ∉ Set.range h → B (h i) j = 0)
    (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (head : ∀ i j, (U (h i) j).intDegree ≤ 0)
    (regG : ∀ i j, (G i j).intDegree ≤ 0)
    (pencil : ∀ j, rationalRead (Q*diagonal x) (fun i => U i j) =
      (RatFunc.X : RatFunc K) • rationalRead (Q*B) (fun i => U i j))
    (transfer : ∀ j, rationalRead Q (fun i => rationalRowShift G (U i) j) =
      rationalRead (Q*diagonal x) (fun i => U i j)) :
    (∀ i, rationalRowShift G (U i) - x i • U i ∈ regularRationalRows K β) ∧
    (∀ i, (RatFunc.X : RatFunc K)⁻¹ • (x i • U i) - ∑ k, B i k • U k ∈ regularRationalRows K β) ∧
    ∀ i, x i ≠ 0 → ∀ j, (U i j).intDegree ≤ 2 := by
  classical
  let W := regularRationalRows K β
  have headReg (i : α) : U (h i) ∈ W := (mem_regularRationalRows _).mpr (head i)
  have er (j : β) :
      rationalRead Q (fun i => (rationalRowShift G (U i) - x i • U i) j) = 0 := by
    have read : (fun i => (x i • U i) j) = rationalRead (diagonal x) (fun i => U i j) :=
      funext fun i => (rationalRead_diagonal_apply x (fun l => U l j) i).symm
    change rationalRead Q ((fun i => rationalRowShift G (U i) j) - (fun i => (x i • U i) j)) = 0
    rw [map_sub, read, transfer, ← LinearMap.comp_apply, ← rationalRead_mul, sub_self]
  have headB (i : α) : ∑ k, B (h i) k • U k ∈ W := by
    apply W.sum_mem
    intro k _
    by_cases hit : k ∈ Set.range h
    · obtain ⟨l,rfl⟩ := hit
      exact W.smul_mem _ (headReg l)
    · rw [causal _ _ hit, zero_smul]
      exact W.zero_mem
  have er' (j : β) : rationalRead Q (fun i =>
      ((RatFunc.X : RatFunc K)⁻¹ • (x i • U i) - ∑ k, B i k • U k) j) = 0 := by
    let u : ι → RatFunc K := fun i => U i j
    have eq : (fun i => ((RatFunc.X : RatFunc K)⁻¹ • (x i • U i) - ∑ k, B i k • U k) j) =
        (RatFunc.X : RatFunc K)⁻¹ • rationalRead (diagonal x) u - rationalRead B u := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
      rw [rationalRead_diagonal_apply, rationalRead_apply_sum]
    rw [eq, map_sub, map_smul, ← LinearMap.comp_apply, ← rationalRead_mul,
      ← LinearMap.comp_apply, ← rationalRead_mul, pencil j, smul_smul,
      inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul, sub_self]
  have shift (i : ι) : rationalRowShift G (U i) - x i • U i ∈ W := by
    refine (mem_regularRationalRows _).mpr fun j => ?_
    exact rationalKernel_regular_of_literal_read Q h detect _ (er j)
      (fun k => (mem_regularRationalRows _).mp (W.sub_mem
        (rationalRowShift_regular G regG _ (headReg k)) (W.smul_mem _ (headReg k))) j) i
  have prim (i : ι) :
      (RatFunc.X : RatFunc K)⁻¹ • (x i • U i) - ∑ k, B i k • U k ∈ W := by
    refine (mem_regularRationalRows _).mpr fun j => ?_
    refine rationalKernel_regular_of_literal_read Q h detect _ (er' j) (fun k => ?_) i
    have scaled : (RatFunc.X : RatFunc K)⁻¹ • (x (h k) • U (h k)) ∈ W :=
      (mem_regularRationalRows _).mpr fun l =>
        regular_mul (by rw [RatFunc.intDegree_inv, RatFunc.intDegree_X]; decide)
          ((mem_regularRationalRows _).mp (W.smul_mem _ (headReg k)) l)
    exact (mem_regularRationalRows _).mp (W.sub_mem scaled (headB k)) j
  refine ⟨shift, prim, fun i proper => ?_⟩
  apply properClock_intDegree_le_two (rationalRowShift G) x U (rationalRowShift_regular G regG)
    (rationalRowShift_smul G) shift _ i proper
  intro k nz
  refine ⟨fun l => (x k)⁻¹ * B k l, ?_⟩
  have scaled := W.smul_mem (x k)⁻¹ (prim k)
  rw [smul_sub, Finset.smul_sum] at scaled
  have cancel : (x k)⁻¹ • ((RatFunc.X : RatFunc K)⁻¹ • (x k • U k)) =
      (RatFunc.X : RatFunc K)⁻¹ • U k := by
    rw [← smul_comm (RatFunc.X : RatFunc K)⁻¹ (x k)⁻¹, smul_smul, inv_mul_cancel₀ nz, one_smul]
  simpa only [cancel, smul_smul] using scaled

end RKResearch.Certified.Graded.Chronological
