module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.ThirdGate
open Lean.Grind
variable {K : Type} [CommRing K]
def U (a b x : K) := 3*x^2-4*(a+b)*x+6*a*b
def V (a b x : K) := 12*x^2-15*(a+b)*x+20*a*b
def det (a b c : K) :=
    U a b a*(b*U a b b*(c*V a b c)-c*U a b c*(b*V a b b))
    -a*U a b a*(U a b b*(c*V a b c)-U a b c*(b*V a b b))
    +a*V a b a*(U a b b*(c*U a b c)-U a b c*(b*U a b b))
set_option maxHeartbeats 2000000 in
theorem closed (a b c : K) :
    det a b c=6*a*b*(a-b)*(a-c)*(b-c)*
      (c*(a^2+b^2-4*a*b)+a*b*(a+b)) := by
  unfold det U V
  grind only
theorem cubicMultiplierNumerator (a b : K) :
    a*(a-3)+2*(a+b)-2*a*b=(a-1)*(a-2*b) := by grind only
end RKResearch.DIRK14.M4.ThirdGate
#print axioms RKResearch.DIRK14.M4.ThirdGate.closed
#print axioms RKResearch.DIRK14.M4.ThirdGate.cubicMultiplierNumerator
