module

public import Mathlib.Tactic.Ring

/-! Scalar bridges for three literal active heads and the actual fifth
slope loss in strict SDIRK8. The shared-root cases use signed paid reads,
not a continued rational profile at any physical hole. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseThreeHeadPencilScalar

variable {R : Type*} [CommRing R]

/-- The only quadratic ratio terms in the fifth peg cofactor equation
come from the two paid rear linear rows. -/
theorem cofactorRowLinearization (q k z wx wc sx sc fx fc : R)
    (hx : fx = z * sx) (hc : k * fc = 2 * z * sc) :
    q + z ^ 2 * (k ^ 2 * wx * sx + 4 * wc * sc) =
      q + z * (k ^ 2 * wx * fx + 2 * k * wc * fc) := by
  calc
    _ = q + z * (k ^ 2 * wx * (z * sx) + 2 * wc * (2 * z * sc)) := by ring
    _ = q + z * (k ^ 2 * wx * fx + 2 * wc * (k * fc)) := by rw [hx, hc]
    _ = _ := by ring

/-- Differentiation of the exact cofactor, at an already established
ordinary peg, supplies a linear shape row after its true S value. -/
theorem derivativeAtPaidPeg (v d f fd s sd l ld rr rd : R)
    (hf : f = d * s) (hr : rr = -(v * d ^ 2 * s * l)) :
    v * (2 * f * fd * l + f ^ 2 * ld) + sd * rr + s * rd =
      s * (v * d ^ 2 * (s * ld - sd * l) + 2 * v * d * fd * l + rd) := by
  rw [hf, hr]
  ring

/-- The terminal linear shape equation cancels only the true nonzero
rear peg values and the true terminal ratio. -/
theorem terminalLinearShape [IsDomain R] (k z sx sc fx fc dx dc ax ac : R)
    (hz : z ≠ 0) (hsx : sx ≠ 0) (hsc : sc ≠ 0)
    (hfx : fx = z * sx) (hfc : k * fc = 2 * z * sc)
    (hdx : dx = sx * ax) (hdc : dc = sc * ac)
    (ht : k * fx * dc = 2 * fc * dx) :
    k ^ 2 * ac = 4 * ax := by
  have h0 : (z * sx * sc) * (k ^ 2 * ac - 4 * ax) = 0 := by
    calc
      _ = k * k * (z * sx) * (sc * ac) - 2 * (2 * z * sc) * (sx * ax) := by ring
      _ = k * k * fx * dc - 2 * (k * fc) * dx := by rw [hfx, hfc, hdx, hdc]
      _ = k * (k * fx * dc - 2 * fc * dx) := by ring
      _ = 0 := by rw [ht, sub_self, mul_zero]
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hz hsx) hsc))

/-- Total fifth-slope loss pays both constant rows and the independent
cross row, even if the fifth amplitude vanishes. -/
theorem totalSlopeLoss [IsDomain R] (d j rA rT eA eT pad pA pT delta : R)
    (hd : d ≠ 0) (hp : pad ≠ 0) (heA : eA = 0) (heT : eT = 0)
    (hcross : rT * eA - rA * eT = d * j)
    (hA : eA * delta + pad * pA = 0)
    (hT : eT * delta + pad * pT = 0) :
    j = 0 ∧ pA = 0 ∧ pT = 0 := by
  rw [heA, heT, mul_zero, mul_zero, sub_self] at hcross
  rw [heA, zero_mul, zero_add] at hA
  rw [heT, zero_mul, zero_add] at hT
  exact ⟨(mul_eq_zero.mp hcross.symm).resolve_left hd,
    (mul_eq_zero.mp hA).resolve_left hp, (mul_eq_zero.mp hT).resolve_left hp⟩

#print axioms cofactorRowLinearization
#print axioms derivativeAtPaidPeg
#print axioms terminalLinearShape
#print axioms totalSlopeLoss
end RKCert.ReviewedNative.SDIRK8QuadraticReverseThreeHeadPencilScalar
