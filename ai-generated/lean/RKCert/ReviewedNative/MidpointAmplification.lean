module
public import RKCert.ReviewedNative.MidpointTableauBridge
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.MidpointAmplification
open MidpointTableauBridge
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem row_nonnegative (i j : ℕ) : 0 ≤ row (K:=K) i j := by
  induction i using Nat.twoStepInduction with
  | zero => simp [row]
  | one => simp [row]; split <;> positivity
  | more i ih _ =>
    simp only [row]
    exact add_nonneg ih (by split <;> positivity)

theorem A_nonnegative (k : ℕ) (i j : Fin (k+1)) :
    0 ≤ A (K:=K) k i j := by
  simp only [A, Matrix.smul_apply, smul_eq_mul, U]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (row_nonnegative _ _)

theorem b_nonnegative (k : ℕ) (j : Fin (k+1)) :
    0 ≤ b (K:=K) k j := by
  simp only [b, Pi.smul_apply, smul_eq_mul, w]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (add_nonneg (div_nonneg (row_nonnegative _ _) (by positivity))
      (div_nonneg (add_nonneg (row_nonnegative _ _) (row_nonnegative _ _)) (by positivity)))

/-- A nonnegative recurrence dominated by the modified midpoint primitive
is bounded by any geometric supersolution. -/
theorem geometric_majorant (u : ℕ → K) (a r : K)
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (h0 : u 0 ≤ 1) (h1 : u 1 ≤ r)
    (hstep : ∀ i, u (i+2) ≤ u i + 2*a*u (i+1))
    (hs : 1+2*a*r ≤ r^2) (i : ℕ) : u i ≤ r^i := by
  induction i using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more i hi hj =>
    calc
      u (i+2) ≤ u i + 2*a*u (i+1) := hstep i
      _ ≤ r^i + 2*a*r^(i+1) := add_le_add hi
        (mul_le_mul_of_nonneg_left hj (by positivity))
      _ = r^i*(1+2*a*r) := by rw [pow_succ]; ring
      _ ≤ r^i*r^2 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = r^(i+2) := (pow_add r i 2).symm

theorem primitive_one (i : ℕ) :
    MidpointTreeProfile.primitive (K:=K) 1 (fun _=>1) i = (i:K) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [MidpointTreeProfile.primitive]
  | one => simp [MidpointTreeProfile.primitive]
  | more i ih _ =>
    simp [MidpointTreeProfile.primitive, ih, Nat.cast_add]

theorem row_sum (k i : ℕ) (hi : i≤k+1) :
    ∑ j : Fin (k+1), row (K:=K) i j.val = (i:K) := by
  have h := row_action (K:=K) k 1 (fun _=>1) i hi
  rw [primitive_one] at h
  simpa using h.symm

theorem A_row_sum (k : ℕ) (i : Fin (k+1)) :
    ∑ j, A (K:=K) k i j = (k:K)⁻¹*(i.val:K) := by
  simp only [A,Matrix.smul_apply,smul_eq_mul,U,← Finset.mul_sum]
  rw [row_sum k i.val (by omega)]

end RKResearch.Certified.MidpointAmplification
