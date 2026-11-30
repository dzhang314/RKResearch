module

public import Init

/-! Portable cleared integer mirrors for the actual fifth-hole and
star noncubic fifth explanations. The field-level proof uses the same
scalar steps; these mirrors do not require Mathlib. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarNoncubicFifthCleared

theorem starClockNumerator
    (s y delta : Int) (hn : delta ≠ 0)
    (h : (2 * y - 3 * s + 1) * delta = 0) :
    2 * y = 3 * s - 1 := by
  have hz : 2 * y - 3 * s + 1 = 0 :=
    (Int.mul_eq_zero.mp h).resolve_right hn
  omega

theorem actualHoleOriginalCleared
    (b amp deriv mu t s : Int) (hmu : mu ≠ 0) (hh : amp = 0)
    (hsign : b * amp * deriv = mu * t) (hmix : s = t * amp) :
    t = 0 ∧ s = 0 := by
  have hz : mu * t = 0 := by simpa [hh] using hsign.symm
  exact ⟨(Int.mul_eq_zero.mp hz).resolve_left hmu, by simpa [hh] using hmix⟩

theorem signedOrdinalCleared
    (f amp r v denom ell : Int)
    (hzero : f = 0 → amp = 0)
    (h : f * (v * denom * f * ell + amp * r) = 0) :
    v * denom * f * ell + amp * r = 0 := by
  by_cases hz : f = 0
  · simp [hz, hzero hz]
  · exact (Int.mul_eq_zero.mp h).resolve_left hz

#print axioms starClockNumerator
#print axioms actualHoleOriginalCleared
#print axioms signedOrdinalCleared
end RKCert.Portable.SDIRK8StarNoncubicFifthCleared
