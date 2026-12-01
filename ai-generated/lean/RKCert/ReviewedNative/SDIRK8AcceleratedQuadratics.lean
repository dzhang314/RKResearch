module

public import Init.Grind

namespace RKCert.Portable.SDIRK8AcceleratedQuadratics

public theorem profile (u g y : Int) :
  2*(3*u-2)*(y-g*(1+u))*(y-g) -
    (4*u-(1+2*u-u^2)*(2-u))*(y^2-4*g*y+2*g^2) =
  (u-1)^2*(u-2)*y^2-2*g*u*(2*u-1)*(u-2)*y+2*g^2*u^2*(u-1) := by grind

public theorem discriminant (u : Int) :
  (-2*u*(2*u-1)*(u-2))^2 - 4*((u-1)^2*(u-2))*(2*u^2*(u-1)) =
    4*u^3*(u-2)*(2*u^2-6*u+3) := by grind

end RKCert.Portable.SDIRK8AcceleratedQuadratics

#print axioms RKCert.Portable.SDIRK8AcceleratedQuadratics.profile
#print axioms RKCert.Portable.SDIRK8AcceleratedQuadratics.discriminant
