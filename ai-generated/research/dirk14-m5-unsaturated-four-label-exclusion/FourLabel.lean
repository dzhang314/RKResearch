module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.FourLabel

open Lean.Grind

/-- All two-coordinate minors vanish, even if the two kernel rows are dependent. -/
theorem crossKernelMinors {K : Type} [CommRing K]
    (l0 l1 l2 v0 v1 v2 w0 w1 w2 : K)
    (hl : l0*w0+l1*w1+l2*w2=0)
    (hv : v0*w0+v1*w1+v2*w2=0) :
    let q0 := l1*v2-l2*v1
    let q1 := l2*v0-l0*v2
    let q2 := l0*v1-l1*v0
    q0*w1=q1*w0 ∧ q0*w2=q2*w0 ∧ q1*w2=q2*w1 := by grind only

/-- Projective evaluation without division by an actual pole. -/
theorem homogeneousPoleTerm {K : Type} [CommRing K]
    (a0 a1 a2 a3 a4 T U t : K) (h : T=t*U) :
    a0*U^4+a1*T*U^3+a2*T^2*U^2+a3*T^3*U+a4*T^4 =
        U^4*(a0+a1*t+a2*t^2+a3*t^3+a4*t^4) := by rw [h]; grind only

/-- The synthetic quotient removes a root exactly before taking any resultant. -/
theorem deletesQuarticRoot {K : Type} [CommRing K]
    (q0 q1 q2 q3 q4 x t : K) :
    (x-t)*(q1+q2*(x+t)+q3*(x*x+x*t+t*t)+
                       q4*(x*x*x+x*x*t+x*t*t+t*t*t)) =
       (q0+q1*x+q2*x^2+q3*x^3+q4*x^4)-(q0+q1*t+q2*t^2+q3*t^3+q4*t^4) := by grind only

/-- Cross product against the homogeneous evaluation row at infinity. -/
theorem infinityBasis {K : Type} [CommRing K] (l0 l1 l2 : K) :
    l1*1-l2*0=l1 ∧ l2*0-l0*1= -l0 ∧ l0*0-l1*0=0 := by grind only

end RKResearch.DIRK14.M5.FourLabel

#print axioms RKResearch.DIRK14.M5.FourLabel.crossKernelMinors
#print axioms RKResearch.DIRK14.M5.FourLabel.homogeneousPoleTerm
#print axioms RKResearch.DIRK14.M5.FourLabel.deletesQuarticRoot
#print axioms RKResearch.DIRK14.M5.FourLabel.infinityBasis
