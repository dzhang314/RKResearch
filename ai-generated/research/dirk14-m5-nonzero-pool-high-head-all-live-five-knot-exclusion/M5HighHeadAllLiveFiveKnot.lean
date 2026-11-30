module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadAllLiveFiveKnot

open Lean.Grind

theorem clearedCubicInverse {K : Type} [CommRing K]
    (x a delta Q R R0 inv : K)
    (quot : (x-a)*Q=R-R0) (atRoot : R=0)
    (d : delta= -R0) (hinv : delta*inv=1) :
    (x-a)*(Q*inv)=1 := by
  grind only

theorem matchedOutputRemovesHeadAndLocal {K : Type} [CommRing K]
    (J M T L ell v w out1 out2 : K)
    (s : out1=J+M*T+L*ell) (h : out2=M*v+L*w)
    (same : out1=out2) :
    J+M*(T-v)+L*(ell-w)=0 := by
  grind only

theorem omittedAffineMinor {K : Type} [CommRing K]
    (r s t a b c x y z k m : K)
    (ha : x=(k+m*r)*a) (hb : y=(k+m*s)*b) (hc : z=(k+m*t)*c) :
    a*b*(s-r)*z+b*c*(t-s)*x+c*a*(r-t)*y=0 := by
  rw [ha,hb,hc]
  grind only

end RKResearch.DIRK14.M5HighHeadAllLiveFiveKnot

#print axioms RKResearch.DIRK14.M5HighHeadAllLiveFiveKnot.clearedCubicInverse
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveFiveKnot.matchedOutputRemovesHeadAndLocal
#print axioms RKResearch.DIRK14.M5HighHeadAllLiveFiveKnot.omittedAffineMinor
