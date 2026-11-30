module

public import Init

/-! Cleared determinant of the two actual cubic primitives at the second
    nontrap following a single head and a true dirty first body. -/

@[expose] public section
namespace RKResearch.Certified.DIRK12OneHeadCubicGateCore

section
variable {R : Type u} [Lean.Grind.CommRing R]

theorem first_body_eliminate (w y p g : R) :
    (w*y^3*(y-p)+(6*y-4*p)*g) - y*(w*y^2*(y-p)+4*g) =
      2*(y-2*p)*g := by grind

def u2 (w y p g : R) : R := p*w*y*(y-p)+2*g
def u3 (w y p g : R) : R := w*y^2*(y-p)+4*g
def r2 (w y p g : R) : R := p*w*y^2*(y-p)+(2*p+y)*g
def r3 (w y p g : R) : R := w*y^3*(y-p)+(5*y-2*p)*g

theorem second_body_cut (w y p g : R) :
    u2 w y p g * r3 w y p g - u3 w y p g * r2 w y p g =
      g*(y-2*p)*(6*g - p^2*w*y + w*y^3) := by
  unfold u2 u3 r2 r3
  grind

theorem cleared_direct_diagonal_2 (w y p g : R)
    (hg : 6*g = w*y*(p^2-y^2)) :
    (y-p)*u2 w y p g = 2*r2 w y p g := by
  unfold u2 r2
  grind

theorem cleared_direct_diagonal_3 (w y p g : R)
    (hg : 6*g = w*y*(p^2-y^2)) :
    (y-p)*u3 w y p g = 2*r3 w y p g := by
  unfold u3 r3
  grind

end

#print axioms first_body_eliminate
#print axioms second_body_cut
#print axioms cleared_direct_diagonal_2
#print axioms cleared_direct_diagonal_3

end RKResearch.Certified.DIRK12OneHeadCubicGateCore
