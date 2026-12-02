module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OriginCollision

open Lean.Grind

/-- Clear the fixed moments of the two earlier roots without
    imposing any sign or chronological order on their values. -/
theorem thirdLawRemainder {K : Type} [CommRing K]
    (u v c : K) (hu : 7*u=12-7*c) (hv : 7*v=6-7*c*u) :
    245*(c*(u*u-6*v)+v*u)
      = -42*(35*c^3-60*c^2+30*c-4)+192-210*c := by
  have hv' : 7*v=6-c*(7*u) := by grind only
  calc
    _ = 5*(c*((7*u)*(7*u)-42*(7*v))+(7*v)*(7*u)) := by grind only
    _ = _ := by rw [hv',hu]; grind only

/-- A common root of the fixed cubic and the first-three law
    would force the false rational value P(32/35)=0. -/
theorem fixedCubicClash {K : Type} [Field K]
    (u v c : K) (h6 : (6:K) ≠ 0) (h28 : (28:K) ≠ 0)
    (hu : 7*u=12-7*c) (hv : 7*v=6-7*c*u)
    (hP : 35*c^3-60*c^2+30*c-4=0)
    (hg : c*(u*u-6*v)+v*u=0) : False := by
  have ht := thirdLawRemainder u v c hu hv
  rw [hg, hP] at ht
  clear hu hv hg
  have ht0 : (0:K)=192-210*c := by
    calc
      _ = 245*(0:K) := by grind only
      _ = -42*(0:K)+192-210*c := ht
      _ = _ := by grind only
  clear ht
  have he : 6*(35*c-32)=0 := by
    calc
      _ = -(192-210*c) := by grind only
      _ = -(0:K) := by rw [← ht0]
      _ = _ := by grind only
  have hunit : (6 : K)⁻¹*6=1 := Field.inv_mul_cancel h6
  have hc : 35*c=32 := by
    have he' : 35*c-32=0 := by
      calc
        _ = (6 : K)⁻¹*(6*(35*c-32)) := by grind only
        _ = 0 := by rw [he]; grind only
    grind only
  have hz : (0:K)=28 := by
    calc
      _ = 35^2*(35*c^3-60*c^2+30*c-4) := by rw [hP]; grind only
      _ = (35*c)^3-60*(35*c)^2+1050*(35*c)-4900 := by grind only
      _ = _ := by rw [hc]; grind only
  exact h28 hz.symm

end RKResearch.DIRK14.M5.OriginCollision

#print axioms RKResearch.DIRK14.M5.OriginCollision.thirdLawRemainder
#print axioms RKResearch.DIRK14.M5.OriginCollision.fixedCubicClash
