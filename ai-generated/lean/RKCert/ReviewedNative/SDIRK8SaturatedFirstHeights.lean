module

public import Init.Grind

namespace RKCert.Portable.SDIRK8SaturatedFirstHeights

public theorem singletonPole (a : Int) :
    4*(2*a)*(3*a)^2 - ((3*a)^2+2*(3*a)*(2*a)-(2*a)^2)*(2*(3*a)-2*a) = 4*a^3 := by grind

public theorem twoFeedVandermonde (u v a b : Int) :
    (a*u^2+b*v^2) - v*(a*u+b*v) = a*u*(u-v) ∧
    (a*u^2+b*v^2) - u*(a*u+b*v) = b*v*(v-u) := by grind

public theorem singletonThree (w y k x z : Int) :
    2*k*((2*x-z)*y-w) = k*((3*x-2*z)*y-(2*w-x*y)) := by grind

end RKCert.Portable.SDIRK8SaturatedFirstHeights

#print axioms RKCert.Portable.SDIRK8SaturatedFirstHeights.singletonPole
#print axioms RKCert.Portable.SDIRK8SaturatedFirstHeights.twoFeedVandermonde
#print axioms RKCert.Portable.SDIRK8SaturatedFirstHeights.singletonThree
