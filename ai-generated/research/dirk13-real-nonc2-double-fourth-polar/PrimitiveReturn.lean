module

public import Init

@[expose] public section
namespace RKCert.DIRK13FourthPolar
variable {R : Type u} [Lean.Grind.CommRing R]
/-- Cleared evaluation of the root-blocked Jacobi primitive:
30 J_z[(Y-z)(Y-h)Y(Y²-hY+h²/5)]. -/
theorem primitiveReturn (z h : R) :
  5*z^6-6*(z+2*h)*z^5+3*(5*z*h+3*h^2)*z^4-
    (12*z*h^2+2*h^3)*z^3+3*z*h^3*z^2 =
      -z^3*(z-h)^3 := by grind
#print axioms primitiveReturn
end RKCert.DIRK13FourthPolar
