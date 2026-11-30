module

public import Init

@[expose] public section
namespace RKResearch.ERK10ThreeGhostSecondRoot
open Lean.Grind
variable {K : Type} [CommRing K]
def n (t e s : K) := 2*t*s-e*(e-t)
def d3twice (t e s : K) := 2*t*s-e^2
def num (t s : K) := 2*t^2*s
def cleared (t e s x : K) := x*(n t e s*x-num t s)
theorem interpolant (t e s : K) :
    cleared t e s 0=0 ∧ cleared t e s t= -e*(e-t)*t^2 ∧
    cleared t e s e=e*(e-t)*d3twice t e s := by
  unfold cleared n num d3twice; constructor <;> grind only
theorem shiftGuards (t e s : K) :
    num t s-t*n t e s=t*e*(e-t) ∧
    num t s-e*n t e s=(t-e)*d3twice t e s := by
  unfold num n d3twice; constructor <;> grind only
theorem entrance (t e s : K) :
    t*n t e s=t*d3twice t e s+t^2*e ∧
    t^2*d3twice t e s+t^2*e^2=2*t^3*s := by
  unfold n d3twice; constructor <;> grind only
end RKResearch.ERK10ThreeGhostSecondRoot
#print axioms RKResearch.ERK10ThreeGhostSecondRoot.interpolant
