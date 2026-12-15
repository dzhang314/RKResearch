module

public import RKCert.ReviewedNative.Chronological.RationalParameterShift
public import RKCert.ReviewedNative.Chronological.ShiftedStartFlag
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Lean.Elab.Tactic.Omega

public section

/-! # Translating the affine pencil into one starting frame -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι κ : Type*} [Field K] [Fintype ι]

/-- Read a constant matrix over the rational function field. -/
noncomputable abbrev rationalRead (P : Matrix κ ι K) : (ι → RatFunc K) →ₗ[RatFunc K] (κ → RatFunc K) :=
  (P.map (algebraMap K (RatFunc K))).mulVecLin

theorem parameterShift_rationalRead (P : Matrix κ ι K) (a : K) (v : ι → RatFunc K) :
    rationalRead P (parameterShiftVec ι a v) = parameterShiftVec κ a (rationalRead P v) := by
  funext i
  simp only [rationalRead, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    parameterShiftVec_apply, map_sum, map_mul, AlgEquiv.commutes]

/-- The affine pencil kernel at offset `a` of its parameter. -/
noncomputable def rationalPencilKernel (T D : Matrix κ ι K) (a : K) : Submodule (RatFunc K) (ι → RatFunc K) :=
  (rationalRead T - (RatFunc.X + algebraMap K (RatFunc K) a) • rationalRead D).ker

theorem mem_rationalPencilKernel (T D : Matrix κ ι K) (a : K) (v : ι → RatFunc K) :
    v ∈ rationalPencilKernel T D a ↔
      rationalRead T v = (RatFunc.X + algebraMap K (RatFunc K) a) • rationalRead D v := by
  simp [rationalPencilKernel, LinearMap.mem_ker, sub_eq_zero]

private theorem shift_mem_rationalPencilKernel (T D : Matrix κ ι K) (a b : K)
    {v : ι → RatFunc K} (hv : v ∈ rationalPencilKernel T D b) :
    parameterShiftVec ι a v ∈ rationalPencilKernel T D (a+b) := by
  rw [mem_rationalPencilKernel] at hv ⊢
  rw [parameterShift_rationalRead, parameterShift_rationalRead, hv]
  funext i
  simp only [parameterShiftVec_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_add,
    parameterShift_X, AlgEquiv.commutes, add_assoc]

/-- The shifted affine kernels are exactly the translates of the
single kernel at offset zero (or at any other fixed offset). -/
theorem map_rationalPencilKernel (T D : Matrix κ ι K) (a b : K) :
    (rationalPencilKernel T D b).map (parameterShiftVec ι a) = rationalPencilKernel T D (a+b) := by
  refine Submodule.ext fun v => ?_
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact shift_mem_rationalPencilKernel T D a b hu
  · intro hv
    refine ⟨parameterShiftVec ι (-a) v, ?_, ?_⟩
    · simpa only [← add_assoc, neg_add_cancel, zero_add] using
        shift_mem_rationalPencilKernel T D (-a) (a+b) hv
    · rw [parameterShiftVec_add, add_neg_cancel, parameterShiftVec_zero]


/-- Every translated finite chain yields a point of the corresponding
semilinear start space. The chain states themselves are not required to
lie in a fixed frame. -/
theorem mem_shiftedStarts_of_rational_chain (P T D : Matrix κ ι K)
    {t : ℕ} (r : ℕ → ι → RatFunc K)
    (primitive : ∀ j ≤ t, r j ∈ rationalPencilKernel T D (j : K))
    (step : ∀ j < t, rationalRead P (r (j+1)) = rationalRead T (r j)) :
    r 0 ∈ shiftedStarts ((rationalRead P).comp (parameterShiftVec ι (1 : K))) (rationalRead T)
      (rationalPencilKernel T D 0) t := by
  let A := (rationalRead P).comp (parameterShiftVec ι (1 : K))
  let S := shiftedStarts A (rationalRead T) (rationalPencilKernel T D 0)
  have in_kernel (j : ℕ) (hj : j ≤ t) :
      parameterShiftVec ι (-(j:K)) (r j) ∈ rationalPencilKernel T D 0 := by
    simpa only [neg_add_cancel] using shift_mem_rationalPencilKernel T D (-(j:K)) (j:K)
      (primitive j hj)
  have in_start (n j : ℕ) (hj : j+n ≤ t) :
      parameterShiftVec ι (-(j:K)) (r j) ∈ S n := by
    induction n generalizing j with
    | zero =>
      change parameterShiftVec ι (-(j:K)) (r j) ∈ shiftedStarts A (rationalRead T) _ 0
      rw [shiftedStarts_zero]
      exact in_kernel j (by omega)
    | succ n ih =>
      refine (mem_shiftedStarts_succ _ _ _).mpr
        ⟨in_kernel j (by omega), _, ih (j+1) (by omega), ?_⟩
      change rationalRead P (parameterShiftVec ι (1 : K)
        (parameterShiftVec ι (-(↑(j+1):K)) (r (j+1)))) =
        rationalRead T (parameterShiftVec ι (-(j:K)) (r j))
      have ha : (1:K) + -(↑(j+1):K) = -(j:K) := by
        rw [Nat.cast_succ, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
      rw [parameterShiftVec_add, ha, parameterShift_rationalRead, parameterShift_rationalRead,
        step j (by omega)]
  have hz : parameterShiftVec ι (-(↑(0:ℕ):K)) (r 0) = r 0 := by
    funext i
    rw [parameterShiftVec_apply, Nat.cast_zero, neg_zero, parameterShift_zero]
  have h := in_start t 0 (by omega)
  rw [hz] at h
  exact h


/-- A chain with a live head certifies early stabilization for the
translated rational pencil as soon as its length pays the codimension. -/
theorem exists_rationalChain_fixed (P T D : Matrix κ ι K)
    {H : Submodule (RatFunc K) (ι → RatFunc K)}
    (leK : H ≤ rationalPencilKernel T D 0) (dead : H ≤ (rationalRead T).ker)
    {t : ℕ} (r : ℕ → ι → RatFunc K)
    (primitive : ∀ j ≤ t, r j ∈ rationalPencilKernel T D (j : K))
    (step : ∀ j < t, rationalRead P (r (j+1)) = rationalRead T (r j))
    (live : r 0 ∉ H)
    (paid : Module.finrank (RatFunc K) (rationalPencilKernel T D 0) ≤
      Module.finrank (RatFunc K) H+t) :
    let S := shiftedStarts ((rationalRead P).comp (parameterShiftVec ι (1 : K))) (rationalRead T)
      (rationalPencilKernel T D 0)
    ∃ a < t, H < S a ∧ S (a+1) = S a := by
  apply exists_shiftedStarts_fixed _ _ _ leK dead paid
  exact fun h => live (h (mem_shiftedStarts_of_rational_chain P T D r primitive step))

end RKResearch.Certified.Graded.Chronological
