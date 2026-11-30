module

public import Mathlib.Tactic.Ring

/-! Scalar signed Bezout reduction and actual ordinary hole of the quadratic
reverse, pure quintic, actual silent-eighth chart. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReversePureQuinticScalar

variable {R : Type*} [CommRing R]

/-- A unit adjacent divided-difference determinant licenses cofactor
division even when the reverse and mixed numerators have common roots. -/
theorem cofactorDivision (s w a b c d : R)
    (hBez : s * a + b * w = 1) (hMul : w * d = s * c) :
    d = s * (a * d + b * c) := by
  calc
    d = 1 * d := by simp
    _ = (s * a + b * w) * d := by rw [hBez]
    _ = s * (a * d) + b * (w * d) := by ring
    _ = s * (a * d + b * c) := by rw [hMul]; ring

/-- At an ordinary shared root the genuine amplitude is zero as an
immediate consequence of the paid signed pair. -/
theorem zeroAtOrdinaryHole [IsDomain R] (h b d μ t : R)
    (hb : b ≠ 0) (hd : d ≠ 0) (ht : t = 0)
    (hRead : b * h * d = μ * t) : h = 0 := by
  rw [ht, mul_zero] at hRead
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hRead).resolve_right hd)).resolve_left hb

#print axioms cofactorDivision
#print axioms zeroAtOrdinaryHole
end RKCert.ReviewedNative.SDIRK8QuadraticReversePureQuinticScalar
