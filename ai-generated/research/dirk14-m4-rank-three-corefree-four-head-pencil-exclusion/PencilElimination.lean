module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.Pencil
open Lean.Grind
variable {R : Type} [CommRing R]

def r0 (c0 c2 c3 s p : R) := c0-c2*p-c3*s*p+p^2-s^2*p
def r1 (c1 c2 c3 s p : R) := c1+c2*s+c3*(s^2-p)+s^3-2*s*p

set_option maxHeartbeats 2000000 in
theorem pair_contact (c0 c1 c2 c3 q1 q2 q3 s p : R) :
    r0 c0 c2 c3 s p * r1 q1 q2 q3 s p -
      r1 c1 c2 c3 s p * r0 0 q2 q3 s p =
    (c3-q3)*p^3 + (-c1+c2*q3+c2*s-c3*q2+q1-q2*s)*p^2 +
      (-c0*q3-2*c0*s+c1*q2+c1*q3*s+c1*s^2-c2*q1-c3*q1*s-q1*s^2)*p +
      c0*(q1+q2*s+q3*s^2+s^3) := by
  unfold r0 r1
  grind only

theorem primitive_ratio (q1 q2 q3 s p : R) :
    r0 0 q2 q3 s p * (s*(4*p-s^2)) -
      r1 q1 q2 q3 s p * (p*(s^2-3*p)) =
    -p*((3*q3+2*s)*p^2+(q2*s-3*q1)*p+q1*s^2) := by
  unfold r0 r1
  grind only

theorem linearize (q1 q2 q3 s p : R)
    (h₁ : (3*q3+4*s)*p^2=q1*(s^2-3*p))
    (h₂ : q2*p*s=2*p^2*s-2*q1*(s^2-3*p)) :
    p*(6*p*(s+q3)+q2*s)=0 := by
  calc
    _ = (q2*p*s-(2*p^2*s-2*q1*(s^2-3*p)))+
        2*((3*q3+4*s)*p^2-q1*(s^2-3*p)) := by
          clear h₁ h₂
          grind only
    _ = 0 := by rw [h₁,h₂]; grind only

end RKResearch.DIRK14.M4.Pencil
#print axioms RKResearch.DIRK14.M4.Pencil.pair_contact
#print axioms RKResearch.DIRK14.M4.Pencil.primitive_ratio
#print axioms RKResearch.DIRK14.M4.Pencil.linearize

end
