module

public import Init

/-! Fraction-free scalar checks for the three-retained-donor obstruction.
The characterization of the actual observer rows and their support is mathematical. -/

@[expose] public section
namespace RKResearch.ERK10RawCompression
open Lean.Grind

theorem twoRowIdentity {K : Type} [CommRing K] (z h : K) :
    3*z^4 - 4*(1+h)*z^3 + 6*h*z^2 - (2*h-1)*z^2*(3-2*z) =
      3*z^2*(z-1)^2 := by
  grind only

private def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

/-- Gram determinant scaled by 2520 in each entry. -/
theorem gram :
    420*det3 126 84 60 84 60 45 60 45 35 -
    210*det3 210 84 60 126 60 45 84 45 35 +
    126*det3 210 126 60 126 84 45 84 60 35 -
     84*det3 210 126 84 126 84 60 84 60 45 = 756 := by
  decide

/-- The four scaled integrals of (X^j X(1-X)L_4(X)), for (j=0,1,2,3). -/
theorem jacobi :
    (420-14*210+56*126-84*84+42*60 : Int) = 0 ∧
    (210-14*126+56*84-84*60+42*45 : Int) = 0 ∧
    (126-14*84+56*60-84*45+42*35 : Int) = 0 ∧
    (84-14*60+56*45-84*35+42*28 : Int) = 0 := by
  decide

#print axioms twoRowIdentity
#print axioms gram
#print axioms jacobi
end RKResearch.ERK10RawCompression
