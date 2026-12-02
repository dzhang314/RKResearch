module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.NonlocalCubic

open Lean.Grind

/-- Eliminate one genuine local core value before counting states. -/
theorem localSquareElimination {K : Type} [CommRing K]
    (a b p θ u h : K) (hu : a*h+b*u=1) (hs : h*h=p*h+θ*u) :
    b*(h*h)=(b*p-a*θ)*h+θ := by grind only

/-- A two-amplitude signed read; it does not sign either physical weight. -/
theorem signedLocalProduct {K : Type} [CommRing K]
    (w1 w2 u1 u2 h1 h2 : K) (hc : w1*u1+w2*u2=0) :
    w1*u1*h1+w2*u2*h2=w1*u1*(h1-h2) := by grind only

/-- Clear the two Cauchy contributions before using any simple residue. -/
theorem cauchyNumerator {K : Type} [CommRing K]
    (G S p l h ω eta : K) (hg : G+S*p=ω*h) :
    -(eta*S)*(p*l) = eta*(G*l)-eta*ω*(h*l) := by grind only

end RKResearch.DIRK14.M5.NonlocalCubic

#print axioms RKResearch.DIRK14.M5.NonlocalCubic.localSquareElimination
#print axioms RKResearch.DIRK14.M5.NonlocalCubic.signedLocalProduct
#print axioms RKResearch.DIRK14.M5.NonlocalCubic.cauchyNumerator
