module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

@[expose] public section

/-! A finite centered-moment read, independent of the coefficient ring,
the clock, the chosen algebra, and any tableau. Only the ten integer
coefficients are decided. -/
namespace RKResearch.Certified.CenteredMoments

open scoped BigOperators

private theorem integer_centered_coefficient (n : Fin 10) :
    (∑ j ∈ Finset.range (n.val + 1),
      (2 : Int)^j * (-1)^(n.val - j) * (n.val.choose j : Int) *
        ((2520 / (j + 1) : Nat) : Int)) =
      if n.val % 2 = 0 then ((2520 / (n.val + 1) : Nat) : Int) else 0 := by
  fin_cases n <;> decide +kernel

private theorem centered_sum {K : Type*} [CommRing K] (z : K) (n : Fin 10) :
    (∑ j ∈ Finset.range (n.val + 1),
      (2 : K)^j * (-z)^(n.val - j) * (n.val.choose j : K) *
        ((2520 / (j + 1) : Nat) : K) * z^j) =
      if n.val % 2 = 0 then ((2520 / (n.val + 1) : Nat) : K) * z^n.val else 0 := by
  have h := congrArg (Int.castRingHom K) (integer_centered_coefficient n)
  simp only [map_sum, map_mul, map_pow, map_ofNat, map_neg, map_natCast, map_one,
    map_zero, apply_ite] at h
  calc
    _ = ∑ j ∈ Finset.range (n.val + 1),
        ((2 : K)^j * (-1)^(n.val - j) * (n.val.choose j : K) *
          ((2520 / (j + 1) : Nat) : K)) * z^n.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have le : j ≤ n.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [neg_pow]
      calc
        _ = ((2 : K)^j * (-1)^(n.val - j) * (n.val.choose j : K) *
            ((2520 / (j + 1) : Nat) : K)) * (z^(n.val - j) * z^j) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel le]
    _ = _ := by
      rw [← Finset.sum_mul]
      by_cases hp : n.val % 2 = 0
      · simp only [hp, ite_true] at h ⊢
        rw [h]
      · simp only [hp, ite_false] at h ⊢
        rw [h, zero_mul]

/-- Shift and rescale any prescribed degree-nine monomial read to the
midpoint. In particular, neither 2 nor the endpoint need be invertible. -/
theorem cleared_centered_power {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (L : R →ₗ[K] K) (x : R) (z : K)
    (moments : ∀ j : Fin 10,
      L (x^j.val) = ((2520 / (j.val + 1) : Nat) : K) * z^j.val) (n : Fin 10) :
    L ((((2 : K) • x) - algebraMap K R z)^n.val) =
      if n.val % 2 = 0 then ((2520 / (n.val + 1) : Nat) : K) * z^n.val else 0 := by
  rw [sub_eq_add_neg, add_pow, map_sum]
  calc
    _ = ∑ j ∈ Finset.range (n.val + 1),
        (2 : K)^j * (-z)^(n.val - j) * (n.val.choose j : K) *
          ((2520 / (j + 1) : Nat) : K) * z^j := by
      apply Finset.sum_congr rfl
      intro j hj
      have bound : j < 10 :=
        Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_of_lt n.isLt)
      have read : L (x^j) = ((2520 / (j + 1) : Nat) : K) * z^j :=
        moments ⟨j, bound⟩
      have term :
          ((2 : K) • x)^j * (-algebraMap K R z)^(n.val - j) * (n.val.choose j : R) =
            ((2 : K)^j * (-z)^(n.val - j) * (n.val.choose j : K)) • x^j := by
        simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_natCast, mul_pow]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      simp only [term, L.map_smul, read, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := centered_sum z n

end RKResearch.Certified.CenteredMoments
