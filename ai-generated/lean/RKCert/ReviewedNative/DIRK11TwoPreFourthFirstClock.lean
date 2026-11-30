module

/-! Literal first reverse quadratic read and its monic first-clock algebra. -/@[expose] public section
namespace RKResearch.DIRK11TwoPreFourthFirstClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- No division is hidden in the first actual reverse weighted read. -/
theorem first_weighted_quadratic (x w d G : R)
    (hD : 2*d*x=x^2)
    (hG : 3*G=3*w*d*x^2-w*x^3) :
    6*G=w*x^3 := by
  calc
    6*G = 2*(3*G) := by grind
    _ = w*x^3+3*w*x*(2*d*x-x^2) := by rw [hG]; grind
    _ = _ := by rw [hD]; grind

/-- Physical coefficient zero of the commuting cubic gives the
actual first-root polynomial before canceling live weight and clock. -/
theorem first_old_companion (x w g p u : R)
    (hG : 6*g=w*x^3)
    (hP : g=w*x*(x^2+p*x+u)) :
    w*x*(5*x^2+6*p*x+6*u)=0 := by
  calc
    _=6*g-w*x^3 := by rw [hP]; grind
    _=0 := by rw [hG]; grind

/-- Actual first primitive evaluation recovers its affine B-value;
again keep the whole clock factor before any division. -/
theorem first_old_B (x p u B P IP : R)
    (hQ : 5*x^2+6*p*x+6*u=0)
    (hP : 6*P=x^3)
    (hIP : 12*IP=3*x^4+4*p*x^3+6*u*x^2)
    (hB : IP=B*P) :
    2*x^3*(B+x+p)=0 := by
  calc
    _ = 2*B*(6*P)+2*x^3*(x+p) := by rw [hP]; grind
    _ = 12*IP+2*x^3*(x+p) := by rw [hB]; grind
    _ = x^2*(5*x^2+6*p*x+6*u) := by rw [hIP]; grind
    _ = 0 := by rw [hQ]; grind

end RKResearch.DIRK11TwoPreFourthFirstClock
#print axioms RKResearch.DIRK11TwoPreFourthFirstClock.first_weighted_quadratic
#print axioms RKResearch.DIRK11TwoPreFourthFirstClock.first_old_companion
#print axioms RKResearch.DIRK11TwoPreFourthFirstClock.first_old_B
