module

public import RKCert.ReviewedNative.DIRK12BooleSeventeenPrimeCRTCore
public import RKCert.ReviewedNative.DIRK12RationalBooleSeventeenFlag
public import Mathlib.Algebra.CharP.Defs

@[expose] public section

namespace RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT
open RKResearch

def smooth : Nat := 2^12 * 3^14 * 5^2 * 7^3 * 11^2

theorem smooth_paid : smooth ∣ (Nat.factorial 12)^3 := by decide +kernel
theorem exceptional_seventeen : 17 ∣ M := by decide +kernel

private theorem denom_cast (R : Type*) [CommRing R] :
    (DIRK12RationalBooleSeventeenFlag.D:R) = (smooth:R) * ((M:R) * (17:R)) := by
  calc
    _ = ((smooth*(M*17):Nat):R) := by
      rw [show DIRK12RationalBooleSeventeenFlag.D = ((smooth*(M*17):Nat):Int)
            by decide +kernel, Int.cast_natCast]
    _ = _ := by simp only [Nat.cast_mul,Nat.cast_ofNat]

/-- Every coefficient field inverting 12! has an exact width-17 ordinary
DIRK tableau. The source may be the rational literal or the CRT packet. -/
theorem exactAllAdmissibleFields (F : Type*) [Field F]
    (h : IsUnit (Nat.factorial 12:F)) : Exact F := by
  by_cases hh : IsUnit (DIRK12RationalBooleSeventeenFlag.D:F)
  · exact DIRK12RationalBooleSeventeenFlag.exists_exact_localization hh
  · have hzero : (DIRK12RationalBooleSeventeenFlag.D:F) = 0 := by
      by_contra hn
      exact hh (isUnit_iff_ne_zero.mpr hn)
    rw [denom_cast] at hzero
    have hs : IsUnit (smooth:F) := isUnit_of_dvd_unit
      (Nat.cast_dvd_cast (α:=F) smooth_paid)
      (by simpa only [Nat.cast_pow] using h.pow 3)
    have hm0 := hs.mul_right_eq_zero.mp hzero
    have hm : (M:F) = 0 := by
      rcases mul_eq_zero.mp hm0 with hm | ht
      · exact hm
      · obtain ⟨m,e⟩ := exceptional_seventeen
        rw [e, Nat.cast_mul]
        simp [ht]
    exact exactOverDivisor F (ringChar F) ((ringChar.spec F M).mp hm)

end RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT

#print axioms RKResearch.Certified.DIRK12BooleSeventeenPrimeCRT.exactAllAdmissibleFields
