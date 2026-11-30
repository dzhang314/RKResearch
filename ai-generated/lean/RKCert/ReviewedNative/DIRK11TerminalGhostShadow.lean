module

/-! Cleared scalar receipts for the true terminal-number ghost shadow. -/@[expose] public section
namespace RKResearch.DIRK11TerminalGhostShadow
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The terminal pole supplies the same j appearing in the true Jacobi
quadrature weight, so neither j nor a terminal h value is divided here. -/
theorem jacobi_cancel (d m j f c num jac b k : R)
    (ghost : d*m*j*f = c*num) (card : j*jac*b*m=k) :
    d*f*k = c*num*jac*b := by
  calc
    d*f*k = (d*m*j*f)*jac*b := by rw [← card]; grind
    _ = c*num*jac*b := by rw [ghost]

/-- One actual pure read gives the four coefficients of the affine-over-
monic-quadratic shadow system without dividing by its value. -/
theorem shadow_row (v f0 f1 n0 n1 j jac : R)
    (read : v*(j^2+f1*j+f0)=jac*(n0+n1*j)) :
    v*f0+v*j*f1-jac*n0-jac*j*n1 = -v*j^2 := by grind

/-- Completing all three weighted-head slots before the fourth would
kill the already known live Dh class, including for a distinct-head triple. -/
theorem three_slots (h1 h2 h3 d1 d2 d3 b1 b2 b3 g1 g2 g3
    q p l li : R)
    (r1 : l*d1 = -p*(b1-q*g1))
    (r2 : l*d2 = -p*(b2-q*g2))
    (r3 : l*d3 = -p*(b3-q*g3))
    (grouped : b1*h1+b2*h2+b3*h3=0)
    (square : g1*h1+g2*h2+g3*h3=0)
    (unit : l*li=1) :
    d1*h1+d2*h2+d3*h3=0 := by
  have h : l*(d1*h1+d2*h2+d3*h3)=0 := calc
    l*(d1*h1+d2*h2+d3*h3) = (l*d1)*h1+(l*d2)*h2+(l*d3)*h3 := by grind
    _ = (-p)*(b1*h1+b2*h2+b3*h3)+p*q*(g1*h1+g2*h2+g3*h3) := by
      rw [r1,r2,r3]; grind
    _ = 0 := by rw [grouped,square]; grind
  calc
    d1*h1+d2*h2+d3*h3 = li*(l*(d1*h1+d2*h2+d3*h3)) := by grind
    _ = 0 := by rw [h]; grind

end RKResearch.DIRK11TerminalGhostShadow
#print axioms RKResearch.DIRK11TerminalGhostShadow.jacobi_cancel
#print axioms RKResearch.DIRK11TerminalGhostShadow.shadow_row
#print axioms RKResearch.DIRK11TerminalGhostShadow.three_slots
