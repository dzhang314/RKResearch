module

public import RKCert.ReviewedNative.SDIRK8MiddleMomentMatrix

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
variable {K : Type*} [Field K]

def phi3 (g z p : K) : K := ((4+g*(-96+g*(672+g*-1344))))*z^0*p^0+
  ((9+g*(-216+g*(1512+g*-3024))))*z^0*p^1+
  ((6+g*(-272+g*(4536+g*(-35280+g*(134400+g*(-241920+g*(181440+g*-40320))))))))*z^0*p^2+
  ((1+g*(-56+g*(1176+g*(-11760+g*(58800+g*(-141120+g*(141120+g*-40320))))))))*z^0*p^3+
  ((-10+g*(272+g*(-2352+g*(7392+g*-6720)))))*z^1*p^0+
  ((-14+g*(504+g*(-6384+g*(35616+g*(-90720+g*(100800+g*-40320)))))))*z^1*p^1+
  ((-4+g*(200+g*(-3696+g*(31920+g*(-134400+g*(262080+g*(-201600+g*40320))))))))*z^1*p^2+
  ((8+g*(-272+g*(3136+g*(-14784+g*(26880+g*-13440))))))*z^2*p^0+
  ((5+g*(-216+g*(3360+g*(-23520+g*(75600+g*(-100800+g*40320)))))))*z^2*p^1+
  ((-2+g*(80+g*(-1120+g*(6720+g*(-16800+g*13440))))))*z^3*p^0

end RKResearch.Certified.Graded.DepthEight.CentralPower
