module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.Basic

/-! Scalar gates for the asymmetric eight-clock front-star projection.
The physical chart and arithmetic certificates are recorded separately. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightAsymmetricStarPivot

theorem affine_read_minor {R : Type*} [CommRing R] (a₀ a₁ b₀ b₁ j : R)
    (ha : a₀ + j*a₁ = 0) (hb : b₀ + j*b₁ = 0) :
    a₀*b₁ - a₁*b₀ = 0 := by
  linear_combination b₁*ha - a₁*hb

theorem star_pair_paid {R : Type*} [CommRing R] (w u : R)
    (hw : w^2 - 2*w + u = 0) : 1 + 2*w - w^2 = 1 + u := by
  linear_combination -hw

theorem affine_pivot_rank_loss {R : Type*} [CommRing R] (g₀ g₁ u : R)
    (hG : g₀ + g₁*u = 0) (hz : g₁ = 0) : g₀ = 0 := by
  simpa [hz] using hG

theorem quadratic_pivot_identity {R : Type*} [CommRing R]
    (g₀ g₁ u q₀ q₁ q₂ : R) (hG : g₀ + g₁*u = 0) :
    q₀*g₁^2 - q₁*g₀*g₁ + q₂*g₀^2 = (q₀ + q₁*u + q₂*u^2)*g₁^2 := by
  have h0 : g₀ = -(g₁*u) := by linear_combination hG
  rw [h0]
  ring1

theorem quadratic_pivot_clear {R : Type*} [CommRing R]
    (g₀ g₁ u q₀ q₁ q₂ : R) (hG : g₀ + g₁*u = 0)
    (hQ : q₀ + q₁*u + q₂*u^2 = 0) :
    q₀*g₁^2 - q₁*g₀*g₁ + q₂*g₀^2 = 0 := by
  rw [quadratic_pivot_identity g₀ g₁ u q₀ q₁ q₂ hG, hQ, zero_mul]

theorem quadratic_pivot_guard {K : Type*} [Field K]
    (g₀ g₁ u q₀ q₁ q₂ : K) (hG : g₀ + g₁*u = 0)
    (hQ : q₀ + q₁*u + q₂*u^2 ≠ 0) (hd : g₁ ≠ 0) :
    q₀*g₁^2 - q₁*g₀*g₁ + q₂*g₀^2 ≠ 0 := by
  rw [quadratic_pivot_identity g₀ g₁ u q₀ q₁ q₂ hG]
  exact mul_ne_zero hQ (pow_ne_zero _ hd)

end RKCert.Research.SDIRKEightAsymmetricStarPivot

#print axioms RKCert.Research.SDIRKEightAsymmetricStarPivot.affine_read_minor
#print axioms RKCert.Research.SDIRKEightAsymmetricStarPivot.quadratic_pivot_clear
#print axioms RKCert.Research.SDIRKEightAsymmetricStarPivot.quadratic_pivot_guard
