module

public import Init.Grind

namespace RKCert.Portable.SDIRK8DepthSevenSingleFirstLevel

/-- The doubled and denominator-cleared actual row-2 defect, in g,t,s. -/
public theorem actualFeed (g t s : Int) :
    g^2*(2*t)*(g^2+4*g*t+2*s*t-4*t^2) -
      (g^2+2*g*t-t^2)*(2*g^2*t+s*(2*g*t-t^2)) =
    t*(s*(4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t)) - 2*g^2*t*(3*t-2*g)) := by
  grind

/-- Original linear elimination; it never cancels m, w, or s. -/
public theorem kernelEliminate (s m t n w l : Int) :
    (s*m-t*n)*w - m*(s*w-2*t*l) = t*(2*m*l-n*w) := by
  grind

end RKCert.Portable.SDIRK8DepthSevenSingleFirstLevel

#print axioms RKCert.Portable.SDIRK8DepthSevenSingleFirstLevel.actualFeed
#print axioms RKCert.Portable.SDIRK8DepthSevenSingleFirstLevel.kernelEliminate
