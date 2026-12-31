module
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace RKCert.ReviewedNative.ContinuousMomentSolve
open Matrix Filter
open scoped Topology Matrix BigOperators

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A finite moment system solved by the nonsingular inverse varies
continuously wherever its determinant is nonzero. It also solves the
literal equations throughout a neighborhood of that point. -/
theorem continuous_solve (A : X → Matrix (Fin n) (Fin n) ℝ)
    (b : X → Fin n → ℝ) (x : X)
    (ha : ContinuousAt A x) (hb : ContinuousAt b x)
    (hd : (A x).det≠0) :
    ContinuousAt (fun t => (A t)⁻¹ *ᵥ b t) x ∧
      ∀ᶠ t in 𝓝 x, A t *ᵥ ((A t)⁻¹ *ᵥ b t) = b t := by
  have hdet : ContinuousAt (fun t => (A t).det) x :=
    continuous_id.matrix_det.continuousAt.comp ha
  have hi : ContinuousAt (fun t => (A t)⁻¹) x :=
    (continuousAt_matrix_inv (A x) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd)).comp ha
  constructor
  · have hc : Continuous (fun z : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
        z.1 *ᵥ z.2) := continuous_fst.matrix_mulVec continuous_snd
    exact hc.continuousAt.comp (hi.prodMk hb)
  · filter_upwards [hdet.eventually_ne hd] with t ht
    rw [mulVec_mulVec, mul_nonsing_inv _ ht.isUnit,one_mulVec]

end RKCert.ReviewedNative.ContinuousMomentSolve
