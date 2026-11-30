module

public import Init

@[expose] public section
namespace RKCert.DIRK13EarlyPolar
variable {R : Type u} [Lean.Grind.CommRing R]
/-- A physical quadratic response to y(y-h) at a vertical observation
equals its nonzero head, even though all scalar inputs vanished. -/
theorem load (h inputY inputYY head Jy Jyy : R)
    (hy : inputY=0*Jy) (hyy : inputYY=0*Jyy+head)
    (hs : inputYY-h*inputY=0) : head=0 := by grind
/-- The two true earlier scalar labels are roots of the test. -/
theorem vanish (h : R) : (0:R)*(0-h)=0 ∧ h*(h-h)=0 := by grind
#print axioms load
#print axioms vanish
end RKCert.DIRK13EarlyPolar
