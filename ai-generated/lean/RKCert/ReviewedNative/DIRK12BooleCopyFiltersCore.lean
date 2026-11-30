module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12BooleCopyFiltersCore

variable {R : Type u} [Lean.Grind.CommRing R]

/-- Factor the formal derivative of x²(x-a)²(x-b)². -/
theorem hermite_derivative (x a b : R) :
    2*x*(x-a)^2*(x-b)^2 +
    2*x^2*(x-a)*(x-b)^2 +
    2*x^2*(x-a)^2*(x-b) =
    2*x*(x-a)*(x-b)*(3*x^2-2*(a+b)*x+a*b) := by grind

/-- Lower bound on degree from the earlier distinct roots with multiplicity. -/
theorem three_earlier_doubles_exceed_six (d : Nat) (h : 1+2*3 ≤ d) :
    ¬ d ≤ 6 := by omega

#print axioms hermite_derivative
#print axioms three_earlier_doubles_exceed_six
end RKCert.ReviewedNative.DIRK12BooleCopyFiltersCore
