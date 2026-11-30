module

/-! Scalar cores for the cubic blank and quartic reverse iterate. -/@[expose] public section
namespace RKResearch.ERK11QuadraticEndpointUSeven
open Lean.Grind

theorem oneChargePivot {R : Type} [CommRing R] (m s : R) :
    m*(m*s^2)-(m*s)^2=0 := by grind

theorem companionColumnCross {R : Type} [CommRing R] (s u m n0 n1 : R) :
    ((s-u)*m+n0)*n1-((s-u)*m*s+n1)*n0 =
      (s-u)*m*(n1-s*n0) := by grind

theorem sharedOutgoingEdge {R : Type} [CommRing R] (p q a b e : R)
    (ha : a=e*p) (hb : b=e*q) : q*a-p*b=0 := by rw [ha,hb]; grind

theorem numeratorForTheOtherClock {R : Type} [CommRing R]
    (D S mu m1 s u : R) (h : S=D*(s+u)) (hs : m1=mu*s) :
    S*mu-D*m1=D*mu*u := by rw [h,hs]; grind

end RKResearch.ERK11QuadraticEndpointUSeven
#print axioms RKResearch.ERK11QuadraticEndpointUSeven.oneChargePivot
#print axioms RKResearch.ERK11QuadraticEndpointUSeven.companionColumnCross
#print axioms RKResearch.ERK11QuadraticEndpointUSeven.sharedOutgoingEdge
#print axioms RKResearch.ERK11QuadraticEndpointUSeven.numeratorForTheOtherClock
