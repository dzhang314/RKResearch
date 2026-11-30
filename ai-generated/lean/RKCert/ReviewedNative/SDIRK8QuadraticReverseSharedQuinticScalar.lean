module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Scalar discrepancy and signed ordinary scaling for the shared quintic
SDIRK8 actual silent-eighth chart. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseSharedQuinticScalar

open scoped BigOperators
variable {R : Type*} [CommRing R]

/-- If a weighted relation can fail at only one active coordinate, its paid
zero total implies the actual relation at that coordinate. -/
theorem soleOrdinaryDiscrepancy [IsDomain R] {ι : Type*} [Fintype ι]
    (b d : ι → R) (i : ι) (hb : b i ≠ 0)
    (hoff : ∀ j, j ≠ i → b j * d j = 0)
    (hsum : ∑ j, b j * d j = 0) : d i = 0 := by
  classical
  have heq : (∑ j, b j * d j) = b i * d i :=
    Finset.sum_eq_single i (fun j _ hj => hoff j hj) (by simp)
  exact (mul_eq_zero.mp (heq.symm.trans hsum)).resolve_left hb

/-- The cleared fifth amplitude has the same valid zero at a true ordinary
shared hole as the original signed read. -/
theorem signedOrdinaryScale
    (x ρ q t h w μ D scale : R)
    (hq : D * t = (x - ρ) * q)
    (hw : h * w = μ * t)
    (hs : 44100 * μ * scale = D ^ 2) :
    44100 * (h * (scale * w)) = D * (x - ρ) * q := by
  calc
    44100 * (h * (scale * w)) = 44100 * scale * (h * w) := by ring
    _ = (44100 * μ * scale) * t := by rw [hw]; ring
    _ = D * (D * t) := by rw [hs]; ring
    _ = D * (x - ρ) * q := by rw [hq]; ring

#print axioms soleOrdinaryDiscrepancy
#print axioms signedOrdinaryScale
end RKCert.ReviewedNative.SDIRK8QuadraticReverseSharedQuinticScalar
