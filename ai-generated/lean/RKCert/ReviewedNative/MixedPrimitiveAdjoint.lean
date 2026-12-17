module

public import RKCert.ReviewedNative.ProjectedMomentContext
public import RKCert.ReviewedNative.ReflectedPolynomialBudget

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Move a paid mixed primitive across the actual weighted pairing

Both directions use the one common-variable scalar integration by parts
from ContextCompletion. The reflected terminal is converted to the same
scalar convention by finite-unit affine substitution. -/

namespace RKResearch.Certified.Graded

open RKResearch Polynomial RKResearch.ContextCompletion
open scoped Matrix

variable {ι K : Type*} [Fintype ι] [Field K] {p : ℕ}

/-- Symmetry of the actual weighted pairing; the weight can be signed. -/
theorem row_weight_pair_comm (b x y : ι → K) :
    row (diag b x) y = row (diag b y) x := by
  rw [Reverse.row_diag, row_apply, dotProduct_comm, ← row_apply]

/-- Moving the original primitive changes its scalar action from the left
primitive to the right primitive. No low-model or tableau-order premise is
needed in this move; only the actual adjoint and paid scalar denominators. -/
theorem weighted_polynomial_pair_move_forward_primitive (A : Matrix ι ι K) (b : ι → K)
    (live : ∀ i, b i ≠ 0) (units : PaidUnits K p) (x y : ι → K) (P Q : K[X])
    (pay : P.natDegree + Q.natDegree + 2 ≤ p) :
    (row (diag b y) (mat A x) = unitMoment (primitive P * Q)) ↔
      (row (diag b (mat (normalizedReflection A b) y)) x =
        unitMoment (P * (C (unitMoment Q) - primitive Q))) := by
  rw [row_weight_normalizedReflection A b live, mul_comm (primitive P) Q,
    mul_comm P (C (unitMoment Q) - primitive Q), unitMoment_byParts units Q P (by omega)]

/-- The other primitive move is the same identity with the two inputs
exchanged. -/
theorem weighted_polynomial_pair_move_reflected_primitive (A : Matrix ι ι K) (b : ι → K)
    (live : ∀ i, b i ≠ 0) (units : PaidUnits K p) (x y : ι → K) (P Q : K[X])
    (pay : P.natDegree + Q.natDegree + 2 ≤ p) :
    (row (diag b y) (mat (normalizedReflection A b) x) =
      unitMoment ((C (unitMoment P) - primitive P) * Q)) ↔
      (row (diag b (mat A y)) x = unitMoment (P * primitive Q)) := by
  rw [row_weight_pair_comm b y (mat (normalizedReflection A b) x),
    row_weight_pair_comm b (mat A y) x, mul_comm (C (unitMoment P) - primitive P) Q,
    mul_comm P (primitive Q)]
  exact (weighted_polynomial_pair_move_forward_primitive A b live units y x Q P (by omega)).symm

/-- The actual reflected terminal written with the same scalar right
primitive as the mixed move. The word model still lives in its own
numerical clock before affine substitution. -/
theorem rooted_normalized_opposite_polynomial_right_terminal {s h ℓ : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b x y : Fin s → K}
    (ho : HasOrder p A b) (live : ∀ i, b i ≠ 0)
    (aligned : reflectedStageRow A b 0 = 0) {P Q : K[X]}
    (dP : P.natDegree ≤ h) (dQ : Q.natDegree ≤ ℓ)
    (hx : x - evalNodes A P ∈ zeroSpace A h)
    (hy : y - evalNodes (normalizedReflection A b) Q ∈
      acWordZeroSpace (normalizedReflection A b) ℓ) (pay : h+ℓ+2 ≤ p) :
    row (diag b (mat (normalizedReflection A b) y)) x =
      unitMoment (P * (C (unitMoment (Q.comp (1-X))) - primitive (Q.comp (1-X)))) := by
  rw [rooted_normalized_opposite_polynomial_advance_pair ho live aligned dP dQ hx hy pay,
    primitive_comp_one_sub (PaidUnits.of_tableau ho) Q (by omega),
    mul_comm (C (unitMoment (Q.comp (1-X))) - primitive (Q.comp (1-X))) P]
  rfl

end RKResearch.Certified.Graded
