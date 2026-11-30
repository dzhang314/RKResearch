module

public import Mathlib.Tactic.Ring

/-! Shared-ordinary-hole-safe scalar rules for quadratic reverse and mixed
quartic profiles in the actual SDIRK8 silent-eighth chart. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseMixedQuarticScalar

variable {R : Type*} [CommRing R]

/-- The total tail fit loss gives two genuinely affine equations in the
mixed coefficient, without dividing any residue. -/
theorem tailCompatibility (k sc sx ec ex uc ux : R) :
    ex * (2 * sc * ux - k * sx * uc) - ux * (2 * sc * ex - k * sx * ec) =
      -k * sx * (uc * ex - ux * ec) := by ring

/-- At a true ordinary hole h is zero by the paid signed read. Thus the
stronger ordinal comparison remains necessary even at a pole. -/
theorem ordinalAtPossibleHole [IsDomain R] (T h m r b μ : R)
    (hb : b ≠ 0) (hRead : h * b = μ * T)
    (hOrd : T * (m * T + h * r) = 0) :
    m * T + h * r = 0 := by
  rcases mul_eq_zero.mp hOrd with ht | hd
  · have he : h * b = 0 := by rw [hRead, ht, mul_zero]
    have hh : h = 0 := (mul_eq_zero.mp he).resolve_right hb
    simp [ht, hh]
  · exact hd

/-- At the exact tail loss, the known nodal factors replace the actual
endpoint profile ratio, using only a true nonzero terminal value. -/
theorem terminalCrossAtLoss [IsDomain R] (k tx tc ex ec dx dc : R)
    (hx : tx ≠ 0) (hFit : tc * ex = tx * ec)
    (hRead : k * tx * dc = 2 * tc * dx) :
    k * ex * dc = 2 * ec * dx := by
  have h : tx * (k * ex * dc - 2 * ec * dx) = 0 := by
    calc
      _ = ex * (k * tx * dc) - 2 * (tx * ec) * dx := by ring
      _ = _ := by rw [hRead, ← hFit]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)

#print axioms tailCompatibility
#print axioms ordinalAtPossibleHole
#print axioms terminalCrossAtLoss
end RKCert.ReviewedNative.SDIRK8QuadraticReverseMixedQuarticScalar
