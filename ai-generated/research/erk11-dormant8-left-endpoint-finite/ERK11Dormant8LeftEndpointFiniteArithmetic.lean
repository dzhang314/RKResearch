module

/-! Portable scalar Christoffel–Darboux identity of the mixed anchored Gram. -/@[expose] public section
namespace RKResearch.ERK11Dormant8LeftEndpointFiniteArithmetic
open Lean.Grind

def j4 {R : Type} [CommRing R] (x : R) : R :=
  1-14*x+56*x^2-84*x^3+42*x^4

def j5 {R : Type} [CommRing R] (x : R) : R :=
  -1+20*x-120*x^2+300*x^3-330*x^4+132*x^5

def kernel {R : Type} [CommRing R] (x y : R) : R :=
  210 * ((3-32*y+108*y^2-144*y^3+66*y^4)
       + x*(-32+388*y-1404*y^2+1956*y^3-924*y^4)
       + x^2*(108-1404*y+5316*y^2-7644*y^3+3696*y^4)
       + x^3*(-144+1956*y-7644*y^2+11256*y^3-5544*y^4)
       + x^4*(66-924*y+3696*y^2-5544*y^3+2772*y^4))

theorem jacobiKernel {R : Type} [CommRing R] (x y : R) :
    (x-y)*kernel x y=105*(j5 x*j4 y-j4 x*j5 y) := by
  unfold kernel j4 j5
  grind

theorem transitiveMinors {R : Type} [CommRing R]
    (A B C D E F u : R) (hu : u*A=1)
    (h₁ : A*D-B*C=0) (h₂ : A*F-B*E=0) :
    C*F-D*E=0 := by
  have h : A*(C*F-D*E)=0 := by
    calc
      _ = C*(A*F-B*E)-E*(A*D-B*C) := by grind
      _ = _ := by rw [h₁,h₂]; grind
  calc
    _ = (u*A)*(C*F-D*E) := by rw [hu]; grind
    _ = u*(A*(C*F-D*E)) := by grind
    _ = _ := by rw [h]; grind

end RKResearch.ERK11Dormant8LeftEndpointFiniteArithmetic
#print axioms RKResearch.ERK11Dormant8LeftEndpointFiniteArithmetic.jacobiKernel
#print axioms RKResearch.ERK11Dormant8LeftEndpointFiniteArithmetic.transitiveMinors
