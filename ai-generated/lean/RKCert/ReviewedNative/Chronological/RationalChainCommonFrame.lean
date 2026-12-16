module

public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts
public import RKCert.ReviewedNative.Chronological.StableShiftedEndpoints

public section

/-! # Translated rational chains and their common frame -/

namespace RKResearch.Certified.Graded.Chronological

variable {K ι κ : Type*} [Field K] [Fintype ι]

/-- Translating each consecutive state back by its offset puts the
rational pencil and its shift equations in the same frame. -/
theorem rational_chain_common_frame (Q T D : Matrix κ ι K)
    {t : ℕ} (r : ℕ → ι → RatFunc K)
    (primitive : ∀ j ≤ t, r j ∈ rationalPencilKernel T D (j : K))
    (step : ∀ j < t, rationalRead Q (r (j+1)) = rationalRead T (r j)) :
    CommonFrameChain ((rationalRead Q).comp (parameterShiftVec ι (1 : K))) (rationalRead T)
      (rationalPencilKernel T D 0) t (fun j => parameterShiftVec ι (-(j:K)) (r j)) := by
  constructor
  · intro j hj
    have p := primitive j hj
    rw [← add_zero (j:K), ← map_rationalPencilKernel] at p
    obtain ⟨v,hv,eq⟩ := Submodule.mem_map.mp p
    change parameterShiftVec ι (-(j:K)) (r j) ∈ rationalPencilKernel T D 0
    rw [← eq, parameterShiftVec_add, neg_add_cancel, parameterShiftVec_zero]
    exact hv
  · intro j hj
    change rationalRead Q (parameterShiftVec ι (1:K)
        (parameterShiftVec ι (-(↑(j+1):K)) (r (j+1)))) =
      rationalRead T (parameterShiftVec ι (-(j:K)) (r j))
    have ha : (1:K) + -(↑(j+1):K) = -(j:K) := by
      rw [Nat.cast_succ, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
    rw [parameterShiftVec_add, ha, parameterShift_rationalRead, parameterShift_rationalRead, step j hj]

/-- Translate a chain in the initial frame to its consecutive
offset pencils. These are the actual guarded-matrix equations
once the zero-offset guard is imposed. -/
theorem rational_chain_of_common_frame (Q T D : Matrix κ ι K)
    {t : ℕ} (r : ℕ → ι → RatFunc K)
    (chain : CommonFrameChain ((rationalRead Q).comp (parameterShiftVec ι (1 : K)))
      (rationalRead T) (rationalPencilKernel T D 0) t r) :
    let s (j : ℕ) := parameterShiftVec ι (j:K) (r j)
    (∀ j ≤ t, s j ∈ rationalPencilKernel T D (j : K)) ∧
      (∀ j < t, rationalRead Q (s (j+1)) = rationalRead T (s j)) := by
  constructor
  · intro j hj
    have p : parameterShiftVec ι (j:K) (r j) ∈
        (rationalPencilKernel T D 0).map (parameterShiftVec ι (j:K)) :=
      Submodule.mem_map_of_mem (chain.state j hj)
    simpa only [map_rationalPencilKernel, add_zero] using p
  · intro j hj
    have e : rationalRead Q (parameterShiftVec ι (1:K) (r (j+1))) =
        rationalRead T (r j) := chain.step j hj
    have e' := congrArg (parameterShiftVec κ (j:K)) e
    rw [← parameterShift_rationalRead, ← parameterShift_rationalRead,
      parameterShiftVec_add, ← Nat.cast_succ] at e'
    exact e'

end RKResearch.Certified.Graded.Chronological
