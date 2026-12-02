module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ZeroBOverlap

open Lean.Grind
variable {K : Type} [CommRing K]

/-- On ordinary rows, only the nonzero ordinary clock must be
    canceled in passing to the common effective-head fit. -/
theorem effectiveTerminal (x xi d s w eff r : K)
    (hs : s = (x-xi)*r) (hw : x*eff = (x-xi)*w)
    (ht : x*d+s*w = 0) : x*(d+r*eff) = 0 := by
  grind only

/-- Differential moment tested on the scalar support hull. -/
theorem onHull (x t q r dq dr s : K) (hq : q=0) :
    (x-t)*(x*(dq*r+q*dr)+2*q*r)-s*x*(q*r) =
      x*(x-t)*dq*r := by
  rw [hq]
  grind only

/-- The second-silent row cannot annul both Gaussian head factors. -/
theorem gaussianFactor (x : K) :
    5*(180*x^2-195*x+26) = (15*x-14)*(60*x-9)+4 := by
  grind only

/-- The repeated-fifth shape's two residual head factors also
    have no allowed common root; this is their cleared resultant. -/
theorem repeatedSilentResultant (l : K) :
    let a0 := 588*l^2-280*l+25
    let a1 := 560*l
    let b0 := -1372*l^2+560*l-25
    let b1 := 6860*l^2-4760*l+225
    let b2 := 6720*l
    b2*a0*a0-b1*a1*a0+b0*a1*a1 =
      1680*l*(14*l-5)^2*(14*l+5)^2 := by
  dsimp
  grind only

end RKResearch.DIRK14.M5.ZeroBOverlap

#print axioms RKResearch.DIRK14.M5.ZeroBOverlap.effectiveTerminal
#print axioms RKResearch.DIRK14.M5.ZeroBOverlap.onHull
#print axioms RKResearch.DIRK14.M5.ZeroBOverlap.gaussianFactor
#print axioms RKResearch.DIRK14.M5.ZeroBOverlap.repeatedSilentResultant
