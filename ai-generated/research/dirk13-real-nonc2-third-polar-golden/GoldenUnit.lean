module

public import Init

@[expose] public section
namespace RKCert.DIRK13Golden
variable {R : Type u} [Lean.Grind.CommRing R]
/-- The numerator needed to reject a scalar return to a golden polar
clock is a unit at both roots, without an ordering or root choice. -/
theorem goldenUnit (t : R) (ht : t^2=3*t-1) :
    (55-144*t)*(55-144*(3-t))=1 := by grind
#print axioms goldenUnit
end RKCert.DIRK13Golden
