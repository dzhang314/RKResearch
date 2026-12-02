module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.InvariantZeroPool

open Lean.Grind

/-- The clean origin and the actual nonzero masked class weight
    detect two different zeros of the true affine multiplier. -/
theorem affineClosed {K : Type} [Field K] (a b t w0 wt : K)
    (ht : t ≠ 0) (hw0 : w0 ≠ 0) (hwt : wt ≠ 0)
    (h0 : w0*a = 0) (h1 : wt*(a+b*t) = 0) :
    a=0 ∧ b=0 := by
  have hmul0 : w0⁻¹*w0=1 := Field.inv_mul_cancel hw0
  have hmult : wt⁻¹*wt=1 := Field.inv_mul_cancel hwt
  have hunit : t*t⁻¹=1 := Field.mul_inv_cancel ht
  have ha : a=0 := by
    calc
      a = w0⁻¹*(w0*a) := by grind only
      _ = 0 := by rw [h0]; grind only
  have hb : a+b*t=0 := by
    calc
      a+b*t = wt⁻¹*(wt*(a+b*t)) := by grind only
      _ = 0 := by rw [h1]; grind only
  have hbt : b*t=0 := by grind only
  refine ⟨ha, ?_⟩
  calc
    b = (b*t)*t⁻¹ := by grind only
    _ = 0 := by rw [hbt]; grind only

/-- Saturation counts class slots, not physically repeated rows. -/
theorem eighteenSlots (g h k t : Nat)
    (hg : 14 ≤ g) (hh : 2 ≤ h) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hc : g+h+k+t ≤ 18) : g=14 ∧ h=2 ∧ k=1 ∧ t=1 := by
  omega

/-- The paid affine relation between the two scalar primitives
    is tested without division by any primitive value. -/
theorem collinearPrimitive {K : Type} [CommRing K]
    (a b c u v w e f : K) :
    u*((b*v)*((e+f*c)*w)-((e+f*b)*v)*(c*w))
      -(a*u)*(v*((e+f*c)*w)-((e+f*b)*v)*w)
      +((e+f*a)*u)*(v*(c*w)-(b*v)*w) = 0 := by
  grind only

end RKResearch.DIRK14.M5.InvariantZeroPool

#print axioms RKResearch.DIRK14.M5.InvariantZeroPool.affineClosed
#print axioms RKResearch.DIRK14.M5.InvariantZeroPool.eighteenSlots
#print axioms RKResearch.DIRK14.M5.InvariantZeroPool.collinearPrimitive
