module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.DisjointInvisible

open Lean.Grind

/-- On an unmasked clock block, the true square has an affine local trace.
    Thus there cannot be three different physical amplitude classes there. -/
theorem twoAmplitudes {K : Type} [Field K] (a b x y z : K)
    (hx : x*x = a+b*x) (hy : y*y = a+b*y) (hz : z*z = a+b*z) :
    x=y ∨ x=z ∨ y=z := by
  by_cases hxy : x=y
  · exact Or.inl hxy
  by_cases hxz : x=z
  · exact Or.inr (Or.inl hxz)
  have hunitxy : (x-y)⁻¹ * (x-y) = 1 :=
    Field.inv_mul_cancel (by intro h; apply hxy; grind only)
  have hunitxz : (x-z)⁻¹ * (x-z) = 1 :=
    Field.inv_mul_cancel (by intro h; apply hxz; grind only)
  have hprodxy : (x-y)*(x+y-b) = 0 := by grind only
  have hprodxz : (x-z)*(x+z-b) = 0 := by grind only
  have hsumxy : x+y-b = 0 := by
    calc
      x+y-b = (x-y)⁻¹*((x-y)*(x+y-b)) := by grind only
      _ = 0 := by rw [hprodxy]; grind only
  have hsumxz : x+z-b = 0 := by
    calc
      x+z-b = (x-z)⁻¹*((x-z)*(x+z-b)) := by grind only
      _ = 0 := by rw [hprodxz]; grind only
  exact Or.inr (Or.inr (by grind only))

/-- The reading of the compensated commutator at the first nonzero input. -/
theorem firstPivot {K : Type} [CommRing K] (x d v : K) :
    x*(d*v)-d*(x*v)-d*(d*v)=-(d*d)*v := by
  grind only

end RKResearch.DIRK14.M5.DisjointInvisible

#print axioms RKResearch.DIRK14.M5.DisjointInvisible.twoAmplitudes
#print axioms RKResearch.DIRK14.M5.DisjointInvisible.firstPivot
