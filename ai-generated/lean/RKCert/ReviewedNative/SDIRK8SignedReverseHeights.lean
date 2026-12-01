module

public import Init.Grind

namespace RKCert.Portable.SDIRK8SignedReverseHeights

public theorem signedFeed (g t u v : Int) :
    g^2*(2*t)*(u*(g^2+4*g*t-4*t^2)+2*v*t) -
      (g^2+2*g*t-t^2)*(2*t*u*g^2+v*(2*g*t-t^2)) =
    t*(v*(4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t)) - 2*g^2*u*t*(3*t-2*g)) := by grind

/-- If vD=u t n and vW=2tuL then the eliminated relation follows from v nonzero, not u nonzero. -/
public theorem cancelLiveFeedOnly (v d u t n w l : Int) :
    v*(2*d*l-n*w) = 2*l*(v*d-u*t*n)-n*(v*w-2*t*u*l) := by grind

end RKCert.Portable.SDIRK8SignedReverseHeights

#print axioms RKCert.Portable.SDIRK8SignedReverseHeights.signedFeed
#print axioms RKCert.Portable.SDIRK8SignedReverseHeights.cancelLiveFeedOnly
