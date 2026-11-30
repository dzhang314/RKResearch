module

/-! Scalar complementary-minor receipts for an actual strictly earlier old proper alias. -/@[expose] public section
namespace RKResearch.DIRK11WeightedFirstK3OldContact
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The six ordinary skew coefficients give the exact symmetric
biquadratic after removing the genuine difference of the two numbers. -/
theorem symmetric_divided_wedge
    (q r a0 a1 a2 a3 d0 d1 d2 d3 : R) :
    (a0+a1*q+a2*q^2+a3*q^3)*(d0+d1*r+d2*r^2+d3*r^3)
      -(d0+d1*q+d2*q^2+d3*q^3)*(a0+a1*r+a2*r^2+a3*r^3) =
    (r-q)*((a0*d1-d0*a1)+(q+r)*(a0*d2-d0*a2)
        +(q^2+q*r+r^2)*(a0*d3-d0*a3)+q*r*(a1*d2-d1*a2)
        +q*r*(q+r)*(a1*d3-d1*a3)+q^2*r^2*(a2*d3-d2*a3)) := by
  grind

/-- The rank-one component has repeated columns. Every two-by-two
minor admits the exact displayed common factor, with no inverse. -/
theorem repeated_column_minor
    (b t a c e d k l : R) :
    (b*a+t*k)*(b*d+t*l)-(b*c+t*k)*(b*e+t*l) =
      b*(b*(a*d-c*e)+t*((a-c)*l+k*(d-e))) := by
  grind

/-- The original affine read rejects either same-coordinate old contact
placement, even when their numbers collide after reduction. -/
theorem old_or_other_affine
    (r q s e0 e1 f1 f2 : R)
    (he : e0+e1*s=0)
    (hs : s=q ∨ f1+f2*(s+r)=0) :
    (e0+e1*q)*(f2*e0-e1*(f1+r*f2))=0 := by
  rcases hs with h | h
  · rw [h] at he
    rw [he]
    clear he h
    grind
  · have hz : f1+r*f2=-(f2*s) := by grind
    rw [hz]
    calc
      _=(e0+e1*q)*f2*(e0+e1*s) := by clear he h hz; grind
      _=0 := by rw [he]; clear he h hz; grind

end RKResearch.DIRK11WeightedFirstK3OldContact
#print axioms RKResearch.DIRK11WeightedFirstK3OldContact.symmetric_divided_wedge
#print axioms RKResearch.DIRK11WeightedFirstK3OldContact.repeated_column_minor
#print axioms RKResearch.DIRK11WeightedFirstK3OldContact.old_or_other_affine
