module

public import Mathlib.Tactic.Ring.Basic

/-! Scalar conclusion of the last folded high/high field fibre. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightDirtySevenBothSingletonBothTwoSDisjointHHLargeFactor

theorem folded_discriminant {R : Type*} [CommRing R] (a b : R) :
    (a + b)^2 - 4 * (a * b) = (a - b)^2 := by ring1

theorem folded_diagonal {K : Type*} [Field K]
    (a b s z : K) (hs : s = a + b) (hz : z = a * b) (h : s^2 = 4 * z) :
    a = b := by
  have he : (a - b) * (a - b) = 0 := by
    rw [hs, hz] at h
    calc
      (a - b) * (a - b) = (a + b)^2 - 4 * (a * b) := by ring1
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp (Or.elim (mul_eq_zero.mp he) id id)

end RKCert.Research.SDIRKEightDirtySevenBothSingletonBothTwoSDisjointHHLargeFactor
