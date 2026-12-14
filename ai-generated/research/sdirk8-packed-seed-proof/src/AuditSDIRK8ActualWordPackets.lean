module

public import AuditSDIRK8ActualAdjoint
public import AuditSDIRK8JoinedAction
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessConstruct
public import RKCert.ReviewedNative.SDIRK8WordPackets
import RKCert.ReviewedNative.FiniteScaledOrderCheck

public section

/-! Specialize the short-word comparison to the selected physical rows.
The double-defect payment and the bounded packet matches remain explicit. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (clocks matAt vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue
open SDIRK8WordPackets (read EndPacketMatch scaled_word_weight_eight)
open Graded (HasACWordOrder)
open scoped Matrix BigOperators

variable {K : Type _} [Field K] [CharZero K] {y : K}

/-- Add back the identity in the four joined physical actions. -/
theorem eval_selected_profile_action (root : eval P y = 0) (k : Fin 4) :
    let x (i : Fin 10) := qEval (vecAt clocks i.val) y
    let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
    B y *ᵥ (fun i => normalizedInputProfile (x i) (g i) k) =
      fun i => normalizedActionProfile (x i) (x i*x i) (g i) k +
        normalizedInputProfile (x i) (g i) k := by
  let T (i : Fin 10) := qEval (matAt selectedInputs i.val k.val) y
  let R (i : Fin 10) := qEval (matAt selectedActions i.val k.val) y
  have h : (B y - 1) *ᵥ T = R := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.sub_apply, Matrix.one_apply]
    exact eval_tableau_action root i k
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  simpa only [T, R, eval_selected_input_profile root, eval_selected_action_profile root,
    Pi.add_def] using sub_eq_iff_eq_add.mp h

theorem eval_selected_rowsum (root : eval P y = 0) :
    B y *ᵥ (1 : Fin 10 → K) = fun i => qEval (vecAt clocks i.val) y := by
  have h := eval_selected_profile_action root 0
  change B y *ᵥ (1 : Fin 10 → K) = fun i => qEval (vecAt clocks i.val) y - 1 + 1 at h
  simpa only [sub_add_cancel] using h

theorem eval_selected_z_ne_zero (root : eval P y = 0) : qEval z y ≠ 0 := by
  have hy : y ≠ 0 := by
    intro hz
    subst y
    have h : eval P (0 : K) = ((P.headD 0 : ℤ) : K) := by
      change ((P.headD 0 : ℤ) : K) + (0 : K) * eval P.tail 0 = _
      rw [zero_mul, add_zero]
    exact (Int.cast_ne_zero.mpr (by decide +kernel : P.headD 0 ≠ 0)) (h.symm.trans root)
  change ((0 : ℚ) : K) + y * qEval ([1/13] : QP) y ≠ 0
  rw [Rat.cast_zero, zero_add, ConstructorInternal.eval_rat_singleton]
  exact mul_ne_zero hy (Rat.cast_ne_zero.mpr (by decide +kernel))

/-- Conditional affine-test order for the unscaled selected tableau. -/
theorem eval_selected_hasACWordOrder_eight (root : eval P y = 0)
    (G0 : (∑ i : Fin 10, b y i *
      (qEval (vecAt selectedDefect i.rev.val) y * qEval (vecAt selectedDefect i.val) y)) = 0)
    (packet : EndPacketMatch (B y) (b y) (fun i => qEval (vecAt clocks i.val) y) (qEval z y)) :
    HasACWordOrder 8 ((qEval z y)⁻¹ • B y) (b y) := by
  have mirror (i : Fin 10) :
      qEval (vecAt clocks i.val) y + qEval (vecAt clocks i.rev.val) y = qEval z y := by
    rw [eval_selected_clock_reflected root i, add_sub_cancel]
  have adjoint (u v : Fin 10 → K) :
      read (b y) u (B y *ᵥ v) = read (b y) (B y *ᵥ u) v :=
    eval_selected_reflected_primitive_pull root G0 u v
  intro t ht h8
  have scaled := scaled_word_weight_eight (eval_selected_rowsum root) mirror adjoint packet t ht h8
  rw [Φ_matrix_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, scaled, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (eval_selected_z_ne_zero root))]

end RKResearch.Certified.SDIRK8ACWordWitness
