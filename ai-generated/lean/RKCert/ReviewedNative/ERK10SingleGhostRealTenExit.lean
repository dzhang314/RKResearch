module

public import Init

@[expose] public section
namespace RKResearch.ERK10SingleGhostRealTenExit
open Lean.Grind
variable {K : Type} [CommRing K]
def h (x : K) := x*(x-1)*(x-2)
def p5 (x : K) := x*(x-2)*(5*x^2-6)
theorem forwardSplit (x k : K) :
    p5 x+(x-2)*k = 2*(2*x+3)*h x+(x-2)*(x^2*(x-2)+k) := by
  unfold p5 h; grind only
theorem reversePrimitive (y c : K) :
    2*y^4-4*c*y^3+2*c^2*y^2=2*y^2*(y-c)^2 := by grind only
theorem secondReading (a c g : K) :
    3*g*c^3-4*g*(a+c)*c^2+6*g*a*c^2=g*c^2*(2*a-c) := by grind only
/-- 240 times the primitive of X²(X-p)², as a completed square. -/
theorem positivePrimitive (x p : K) :
    48*x^5-120*p*x^4+80*p^2*x^3=x^3*(5*(4*p-3*x)^2+3*x^2) := by grind only
/-- 7560 times the definite Beta(6,3) quadratic moment. -/
theorem strictFloor (q : K) :
    45*q^2-60*q+21=5*(3*q-2)^2+1 := by grind only
/-- 317520 times the Gram form of X^3(1-X)^2 on quadratics, scaled a further factor 10. -/
theorem gram (a b c : K) :
    52920*a^2+60480*a*b+37800*a*c+18900*b^2+25200*b*c+8820*c^2
    = 270*(14*a+8*b+5*c)^2+20*(9*b+10*c)^2+70*c^2 := by grind only
end RKResearch.ERK10SingleGhostRealTenExit
#print axioms RKResearch.ERK10SingleGhostRealTenExit.forwardSplit
#print axioms RKResearch.ERK10SingleGhostRealTenExit.reversePrimitive
#print axioms RKResearch.ERK10SingleGhostRealTenExit.secondReading
#print axioms RKResearch.ERK10SingleGhostRealTenExit.positivePrimitive
#print axioms RKResearch.ERK10SingleGhostRealTenExit.strictFloor
#print axioms RKResearch.ERK10SingleGhostRealTenExit.gram
