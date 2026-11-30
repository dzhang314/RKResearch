module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10DirtyAxisShear
open Lean.Grind
variable {K : Type} [CommRing K]

def row (x2 x4 x5 : K) : K := x4+x5-x2

theorem inverseRow (x2 x4 x5 : K) :
    x2 + row x2 x4 x5 - x4 = x5 := by grind only [row]

theorem polynomialCommutation (p x2 x4 x5 : K) :
    row (p*x2) (p*x4) (p*x5) = p*row x2 x4 x5 := by grind only [row]

/-- The only nonlinear split at total degree four not handled by
polynomial-times-whatever: both operands have same-clock nominal
readings and literal dirty patterns (1,0,1). -/
theorem cubicSquareSource (a b r s : K) :
    row ((a+r)*(b+s)) (a*b) ((a+r)*(b+s)) =
    row (a+r) a (a+r) * row (b+s) b (b+s) := by grind only [row]

end RKCert.ReviewedNative.ERK10DirtyAxisShear
#print axioms RKCert.ReviewedNative.ERK10DirtyAxisShear.cubicSquareSource
