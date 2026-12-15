module

public import RKCert.ReviewedNative.RingNodeInterpolation

import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A paid shifted Beta kernel on the integer grid

Column scaling turns the reflected rising-product moments into a Newton
basis. A finite-sum recurrence reduces it to the existing integer
Vandermonde, without any characteristic-zero or positivity assumptions.
-/

namespace RKResearch.Certified.RingNodeInterpolation

open scoped BigOperators Matrix

private theorem ascFactorial_head (s k : ℕ) :
    s.ascFactorial (k+1) = s * (s+1).ascFactorial k := by
  rw [Nat.ascFactorial_succ]
  exact (Nat.succ_ascFactorial s k).symm

/-- The shifted Newton tests are the monomial tests after triangular
elimination. Only the integer-grid determinant needs to be a unit. -/
theorem ascFactorial_newton_kernel
    {R : Type*} [CommRing R] {a n : ℕ}
    (hn : IsUnit ((n+1).factorial : R))
    (z : Fin (n+1) → R)
    (read : ∀ i : Fin (n+1),
      (∑ j : Fin (n+1),
        z j * (((a+i.val+j.val).ascFactorial (n-i.val) : ℕ) : R)) = 0) :
    z = 0 := by
  let P (i j : Fin (n+1)) : R :=
    ((a+i.val+j.val).ascFactorial (n-i.val) : ℕ)
  let S (d : ℕ) (i : Fin (n+1)) : R :=
    ∑ j : Fin (n+1), z j * (j.val : R)^d * P i j
  have vanishes (d : ℕ) : ∀ i : Fin (n+1), d ≤ i.val → S d i = 0 := by
    induction d with
    | zero =>
      intro i _
      simpa only [S, P, pow_zero, mul_one] using read i
    | succ d ih =>
      intro i hdi
      have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      let k : Fin (n+1) := ⟨i.val-1, by omega⟩
      have ik : k.val+1 = i.val := by
        change i.val-1+1 = i.val
        omega
      have nk : n-k.val = n-i.val+1 := by omega
      have hP (j : Fin (n+1)) :
          P k j = ((a+k.val+j.val : ℕ) : R) * P i j := by
        dsimp only [P]
        rw [nk, ascFactorial_head, Nat.cast_mul,
          show a+k.val+j.val+1 = a+i.val+j.val by omega]
      have step : S d k = S (d+1) i + ((a+k.val : ℕ) : R) * S d i := by
        dsimp only [S]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [hP j, Nat.cast_add, pow_succ]
        ring
      rw [ih k (by omega), ih i (by omega), mul_zero, add_zero] at step
      exact step.symm
  let V := (integerVandermonde (R := R) (n+1))ᵀ
  have hV : V *ᵥ z = 0 := by
    funext d
    have hd : d.val ≤ n := Nat.le_of_lt_succ d.isLt
    simpa only [V, S, P, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
      integerVandermonde, Matrix.vandermonde_apply, integerNodes, Fin.val_last,
      Nat.sub_self, Nat.ascFactorial_zero, Nat.cast_one, mul_one, Pi.zero_apply,
      mul_comm] using vanishes d.val (Fin.last n) hd
  have hVdet : IsUnit V.det := by
    change IsUnit ((integerVandermonde (R := R) (n+1))ᵀ).det
    rw [Matrix.det_transpose]
    exact isUnit_det_integerVandermonde hn
  calc
    z = (V⁻¹ * V) *ᵥ z := by rw [Matrix.nonsing_inv_mul V hVdet, Matrix.one_mulVec]
    _ = V⁻¹ *ᵥ (V *ᵥ z) := (Matrix.mulVec_mulVec z V⁻¹ V).symm
    _ = 0 := by rw [hV, Matrix.mulVec_zero]

/-- A positive rising product is a unit when its final factor is
covered by the paid factorial. -/
theorem ascFactorial_isUnit_of_factorial
    {R : Type*} [CommRing R] {s k B : ℕ}
    (paid : IsUnit (B.factorial : R)) (hs : 0 < s) (hk : s+k ≤ B+1) :
    IsUnit ((s.ascFactorial k : ℕ) : R) := by
  induction k with
  | zero => simp only [Nat.ascFactorial_zero, Nat.cast_one, isUnit_one]
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.cast_mul]
    exact (isUnit_natCast_of_factorial paid (by omega : 0 < s+k)
      (by omega : s+k ≤ B)).mul (ih (by omega))

/-- The reciprocal rising-product kernel needed by shifted reflected
probes. The largest cleared factor is exactly within the stated budget. -/
theorem reflected_invAscFactorial_kernel
    {K : Type*} [Field K] {a m n : ℕ} (ha : 0 < a)
    (paid : IsUnit ((a+m+2*n).factorial : K))
    (z : Fin (n+1) → K)
    (read : ∀ i : Fin (n+1),
      (∑ j : Fin (n+1),
        z j * ((((a+j.val).ascFactorial (m+i.val+1) : ℕ) : K)⁻¹)) = 0) :
    z = 0 := by
  let den (j : Fin (n+1)) (v : ℕ) : K :=
    ((a+j.val).ascFactorial (m+v+1) : ℕ)
  let tail (i j : Fin (n+1)) : K :=
    ((a+m+1+i.val+j.val).ascFactorial (n-i.val) : ℕ)
  have den_ne (j : Fin (n+1)) : den j n ≠ 0 := by
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    apply isUnit_iff_ne_zero.mp
    exact ascFactorial_isUnit_of_factorial (s := a+j.val) (k := m+n+1)
      paid (by omega) (by omega)
  have split (i j : Fin (n+1)) : den j i.val * tail i j = den j n := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have e := Nat.ascFactorial_mul_ascFactorial (a+j.val) (m+i.val+1) (n-i.val)
    rw [show a+j.val+(m+i.val+1) = a+m+1+i.val+j.val by omega,
      show m+i.val+1+(n-i.val) = m+n+1 by omega] at e
    simpa only [den, tail, Nat.cast_mul] using congrArg (fun x : ℕ => (x : K)) e
  have scale (i j : Fin (n+1)) : (den j n)⁻¹ * tail i j = (den j i.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    calc
      den j i.val * ((den j n)⁻¹ * tail i j) =
          (den j n)⁻¹ * (den j i.val * tail i j) := by ac_rfl
      _ = 1 := by rw [split, inv_mul_cancel₀ (den_ne j)]
  have hn : IsUnit ((n+1).factorial : K) :=
    factorialUnit_mono (by omega : n+1 ≤ a+m+2*n) paid
  have hz : (fun j => z j * (den j n)⁻¹) = 0 := by
    apply ascFactorial_newton_kernel (a := a+m+1) hn
    intro i
    calc
      (∑ j : Fin (n+1), (z j * (den j n)⁻¹) * tail i j) =
          ∑ j : Fin (n+1), z j * (den j i.val)⁻¹ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc, scale]
      _ = 0 := read i
  funext j
  have h : z j * (den j n)⁻¹ = 0 := congrFun hz j
  exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero (den_ne j))

end RKResearch.Certified.RingNodeInterpolation
