module

public import RKCert.ReviewedNative.SDIRK8MiddleMomentMatrix

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
variable {K : Type*} [Field K]

def phi2 (g z p : K) : K := ((32+g*(-448+g*1344)))*z^0*p^0+
  ((72+g*(-1008+g*3024)))*z^0*p^1+
  ((48+g*(-1568+g*(17808+g*(-87360+g*(188160+g*(-161280+g*40320)))))))*z^0*p^2+
  ((8+g*(-336+g*(5040+g*(-33600+g*(100800+g*(-120960+g*40320)))))))*z^0*p^3+
  ((-80+g*(1344+g*(-6048+g*6720))))*z^1*p^0+
  ((-112+g*(2744+g*(-21840+g*(68880+g*(-87360+g*40320))))))*z^1*p^1+
  ((-32+g*(1176+g*(-15120+g*(84000+g*(-201600+g*(181440+g*-40320)))))))*z^1*p^2+
  ((64+g*(-1456+g*(10080+g*(-23520+g*13440)))))*z^2*p^0+
  ((40+g*(-1232+g*(12768+g*(-53760+g*(87360+g*-40320))))))*z^2*p^1+
  ((-16+g*(448+g*(-4032+g*(13440+g*-13440)))))*z^3*p^0

end RKResearch.Certified.Graded.DepthEight.CentralPower
