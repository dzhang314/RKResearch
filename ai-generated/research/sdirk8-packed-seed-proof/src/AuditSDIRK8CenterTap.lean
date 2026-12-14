module

public import AuditSDIRK8ActualBasisInverse
public import Mathlib.Data.Fin.Rev
import Lean.Elab.Tactic.Omega

public section

/-! Only the last column of the stored basis matters for the central tap.
No adjoint, moment or full four-profile action theorem is needed. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped Matrix BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem middle_last {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval (matAt selectedMiddle 4 4) y = qEval xiSeed y := by
  let U := evalMatrix y 5 5 selectedBasis
  let V := evalMatrix y 5 5 selectedBasisInv
  let Q := evalMatrix y 5 5 selectedCorner
  let M := evalMatrix y 5 5 selectedMiddle
  let k := Fin.last 4
  have h4 : (4 : ℕ) < 5 := by decide
  have lastCol (i : Fin 5) : U i k = if i = k then 1 else 0 := by
    change qEval (matAt selectedBasis i.val 4) y = _
    rw [selectedBasis, matAt_mat i.isLt h4, ite_eq_right (lt_irrefl (4 : ℕ))]
    by_cases hi : i = k
    · subst i
      change qEval ([1] : QP) y = 1
      exact eval_one
    · rw [ite_eq_right (show i.val ≠ 4 from fun h => hi (Fin.ext h)), ite_eq_right hi,
        show qEval ([] : QP) y = 0 from rfl]
  have corner : Q k k = qEval xiSeed y := by
    change qEval (matAt selectedCorner 4 4) y = _
    simp only [selectedCorner, matAt_mat h4 h4, ite_eq_right (lt_irrefl (4 : ℕ))]
  have hM : M = Vᵀ * (Q * V) := by
    simp only [M, V, Q, eval_mm root, eval_tr]
  have inv : V * U = 1 := eval_basis_inverse_mul_basis root
  have basis : Uᵀ * (M * U) = Q := by
    rw [hM, Matrix.mul_assoc Vᵀ, Matrix.mul_assoc Q, inv, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.transpose_mul, inv, Matrix.transpose_one, Matrix.one_mul]
  change M k k = _
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, lastCol, ite_mul, mul_ite,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    corner] using congrArg (fun W : Matrix (Fin 5) (Fin 5) K => W k k) basis

/-- The literal weighted entry of B minus its identity part on the cut. -/
theorem eval_selected_center_tap {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    qEval (rawWeightOf tableau 5) y *
      (qEval (rawBOf tableau 5 4) y - (if (5 : Fin 10) = 4 then 1 else 0)) =
        qEval xiSeed y := by
  rw [eval_tableau_rear_left root 5 4 (by decide) (by decide),
    ← mul_assoc, eval_constructor_weight_mul_inverseWeight root 5, one_mul]
  exact middle_last root

/-- With both columns supported on slots 4 through 9, the two-dimensional
sum has just one possible contributor: 4 ≤ j < i ≤ 5. -/
private theorem one_entry {K : Type*} [CommRing K]
    (b u v : Fin 10 → K) (B : Fin 10 → Fin 10 → K) (ξ : K)
    (upper : ∀ i j : Fin 10, i.val ≤ j.val →
      B i j - (if i = j then 1 else 0) = 0)
    (tap : b 5 * (B 5 4 - (if (5 : Fin 10) = 4 then 1 else 0)) = ξ)
    (hu : ∀ i : Fin 10, i.val < 4 → u i = 0)
    (hv : ∀ i : Fin 10, i.val < 4 → v i = 0) :
    (∑ i, b i * u i.rev * (∑ j, B i j * v j)) - (∑ i, b i * u i.rev * v i) =
      ξ * u 4 * v 4 := by
  let N (i j : Fin 10) := B i j - (if i = j then 1 else 0)
  have diff (i : Fin 10) : (∑ j, B i j * v j) - v i = ∑ j, N i j * v j := by
    simp only [N, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have off (i j : Fin 10) (h : ¬(i = 5 ∧ j = 4)) :
      b i * u i.rev * (N i j * v j) = 0 := by
    by_cases hi : i.rev.val < 4
    · rw [hu i.rev hi, mul_zero, zero_mul]
    by_cases hj : j.val < 4
    · rw [hv j hj, mul_zero, mul_zero]
    have hij : i.val ≤ j.val := by
      rw [Fin.val_rev] at hi
      by_contra e
      exact h ⟨Fin.ext (show i.val = 5 by omega), Fin.ext (show j.val = 4 by omega)⟩
    rw [show N i j = 0 from upper i j hij, zero_mul, mul_zero]
  calc
    _ = ∑ i, ∑ j, b i * u i.rev * (N i j * v j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, diff, Finset.mul_sum]
    _ = b 5 * u (5 : Fin 10).rev * (N 5 4 * v 4) := by
      rw [Finset.sum_eq_single (5 : Fin 10)]
      · exact Finset.sum_eq_single 4
          (fun j _ hj => off 5 j (fun h => hj h.2))
          (fun h => (h (Finset.mem_univ _)).elim)
      · exact fun i _ hi => Finset.sum_eq_zero fun j _ => off i j (fun h => hi h.1)
      · exact fun h => (h (Finset.mem_univ _)).elim
    _ = _ := by
      rw [show (5 : Fin 10).rev = 4 by decide, ← tap]
      dsimp only [N]
      ac_rfl

theorem eval_selected_center_pairing {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (u v : Fin 10 → K)
    (hu : ∀ i : Fin 10, i.val < 4 → u i = 0)
    (hv : ∀ i : Fin 10, i.val < 4 → v i = 0) :
    let b (i : Fin 10) := qEval (rawWeightOf tableau i) y
    let B (i j : Fin 10) := qEval (rawBOf tableau i j) y
    (∑ i, b i * u i.rev * (∑ j, B i j * v j)) - (∑ i, b i * u i.rev * v i) =
      qEval xiSeed y * u 4 * v 4 := by
  refine one_entry (fun i => qEval (rawWeightOf tableau i) y) u v
    (fun i j => qEval (rawBOf tableau i j) y) (qEval xiSeed y) ?_
    (eval_selected_center_tap root) hu hv
  intro i j hij
  rw [eval_rawB_sub_identity, strictLower_upper_empty i j hij, show qEval ([] : QP) y = 0 from rfl]

end RKResearch.Certified.SDIRK8ACWordWitness
