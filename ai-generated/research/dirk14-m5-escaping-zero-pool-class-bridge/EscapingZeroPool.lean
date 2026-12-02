module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.EscapingZeroPool

open Lean.Grind
variable {K : Type} [CommRing K]

/-- On the actual complementary mask the signed square, with
    zero q pool, measures the grade-four escape offset. -/
theorem localSquareEscape (qww qw g p : K)
    (hs : qww+2*g*qw=p*qw) :
    qww+(g-p)*qw=-g*qw := by
  grind only

/-- The ordinary grid head and clean masses are distinct physical
    class sums, and opposite only after the zero-pool proof. -/
theorem cleanSignedMass (r t g w h c eta : K)
    (hz : h+c=0) (hb : h*w*((r-t)*g)=eta) :
    c*((r-t)*w)*g = -eta := by
  grind only

/-- Applying the two exact mixed moments eliminates a moving pole
    without division by the first moment. -/
theorem momentHankel (l a b c : K) (h0 : l*a=b) (h1 : l*b=c) :
    a*c-b*b=0 := by
  grind only

end RKResearch.DIRK14.M5.EscapingZeroPool

#print axioms RKResearch.DIRK14.M5.EscapingZeroPool.localSquareEscape
#print axioms RKResearch.DIRK14.M5.EscapingZeroPool.cleanSignedMass
#print axioms RKResearch.DIRK14.M5.EscapingZeroPool.momentHankel
