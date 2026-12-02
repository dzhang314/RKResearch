module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.TwoHeadOverlap

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Divisibility by the synthetic quadratic at the two ordinary
    retained roots; the omitted clock is not a fitted observation. -/
theorem syntheticCubic (a b c d y v : K) :
    a*y^3 + b*y^2 + c*y + d =
      (y-v)*(a*y^2+(a*v+b)*y+(a*v^2+b*v+c)) +
        (a*v^3+b*v^2+c*v+d) := by
  grind only

/-- At the two guarded endpoint fits, the computed line has exactly
    the original slope and intercept after common denominator clearing. -/
theorem endpointAffine (l n w qf qs pf ps e f : K)
    (hf : pf = qf*(e+l*f)) (hs : ps*w = qs*(e*n+f*w)) :
    let s := n*l-w
    let den := l*qf*qs*s
    let ee := (ps*l*qf-pf*qs)*l*w
    let ff := pf*qs*n*l-ps*l*qf*w
    ee = den*e ∧ ff = den*f := by
  dsimp
  constructor
  · calc
      _ = (ps*w)*(l*l*qf)-pf*qs*l*w := by grind only
      _ = _ := by rw [hf,hs]; grind only
  · calc
      _ = pf*qs*n*l-(ps*w)*l*qf := by grind only
      _ = _ := by rw [hf,hs]; grind only

/-- One multiplication step in the division-free power remainder. -/
theorem powerRemainderStep (a h0 h1 r0 r1 y : K) :
    a*y*(r0+r1*y)-(-h0*r1+(a*r0-h1*r1)*y) =
      r1*(a*y^2+h1*y+h0) := by
  grind only

end RKResearch.DIRK14.M5.TwoHeadOverlap

#print axioms RKResearch.DIRK14.M5.TwoHeadOverlap.syntheticCubic
#print axioms RKResearch.DIRK14.M5.TwoHeadOverlap.endpointAffine
#print axioms RKResearch.DIRK14.M5.TwoHeadOverlap.powerRemainderStep
