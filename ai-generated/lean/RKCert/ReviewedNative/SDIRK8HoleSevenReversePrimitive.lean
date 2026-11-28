module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenReversePrimitive

open scoped BigOperators

/-- Local cancellation on the supported column. The ordinary and reverse
ratios need agree only where the column is nonzero, away from the hole. -/
theorem supportedProbe {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (B W V : ι → R) (i : ι) (f : R)
    (hw : W i = 0) (hzero : ∑ j, W j * V j = 0)
    (hlocal : ∀ j ≠ i, V j = 0 ∨ B j = f * W j) :
    (∑ j, B j * V j) = B i * V i := by
  have hp : (∑ j, (B j - f * W j) * V j) = B i * V i := by
    rw [Finset.sum_eq_single i]
    · simp [hw]
    · intro j _ jne
      rcases hlocal j jne with hz | hz <;> simp [hz]
    · simp
  simpa only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hzero,
    mul_zero, sub_zero] using hp

/-- Polynomial primitive transfer for one monomial. Only the two stated
moments of H are used, so a caller can bound all paid degrees separately. -/
theorem monomialTransfer {F : Type*} [Field F] [CharZero F]
    (h : ℕ → F) (n j : ℕ) (β r : F)
    (h₀ : (∑ i ∈ Finset.range n, h i / ((i : F)+1)) = β)
    (hj : (∑ i ∈ Finset.range n, h i / ((i : F)+(j : F)+2)) = β*r^(j+1)) :
    (∑ i ∈ Finset.range n, h i / ((i : F)+1) / ((i : F)+(j : F)+2))
      = β*(1-r^(j+1))/((j : F)+1) := by
  have hs (i : ℕ) : h i / ((i : F)+1) / ((i : F)+(j : F)+2) =
      (h i / ((i : F)+1) - h i / ((i : F)+(j : F)+2))/((j : F)+1) := by
    have hI : ((i : F)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
    have hJ : ((j : F)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    have hIJ : ((i : F)+(j : F)+2) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero (i+j+1))
    field_simp
    ring
  simp_rw [hs, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [← div_eq_mul_inv] at h₀ hj ⊢
  rw [h₀, hj]
  congr 1
  ring

/-- Cleared primitive read for the actual star tail. -/
theorem starClockCubic {R : Type*} [CommRing R] [NoZeroDivisors R]
    (γ ξ : R) (hγ : γ ≠ 0)
    (h : γ^3*(ξ^3-6*ξ^2+6*ξ)=3*γ^3*(ξ^2-4*ξ+2)) :
    ξ^3-9*ξ^2+18*ξ-6=0 := by
  have hz : γ^3*(ξ^3-9*ξ^2+18*ξ-6)=0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hγ)

/-- The ordinary-silent eighth primitive read has genuinely nonzero gap
slope in characteristic zero; the exact exceptional quadratic is retained. -/
theorem silentGapSlope {F : Type*} [Field F] [CharZero F]
    (ξ u : F)
    (h : 3*(ξ^2-4*ξ+2)*u=2*(ξ^3-6*ξ^2+9*ξ-3)) :
    ξ^2-4*ξ+2 ≠ 0 := by
  intro h0
  have h2 : (2 : F) * (ξ^3-6*ξ^2+9*ξ-3) = 0 := by
    simpa [h0] using h.symm
  have h3 : ξ^3-6*ξ^2+9*ξ-3 = 0 := (mul_eq_zero.mp h2).resolve_left (show (2 : F) ≠ 0 by norm_num)
  have h1 : ξ=1 := by linear_combination (ξ-2)*h0 - h3
  rw [h1] at h0
  norm_num at h0

end RKCert.ReviewedNative.SDIRK8HoleSevenReversePrimitive
