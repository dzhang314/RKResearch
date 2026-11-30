module

public import Init

@[expose] public section
namespace RKCert.DIRK13FifthCalibration
variable {R : Type u} [Lean.Grind.CommRing R]
def pivotA (t z:R):=
  -5*t^7*z^3 + 108*t^7*z + 32*t^7 + 3*t^6*z^4 + 89*t^6*z^3 - 88*t^6*z^2 - 772*t^6*z - 48*t^6 - 54*t^5*z^4 - 509*t^5*z^3 + 992*t^5*z^2 + 1048*t^5*z - 160*t^5 + 333*t^4*z^4 + 809*t^4*z^3 - 2960*t^4*z^2 + 1048*t^4*z - 48*t^4 - 756*t^3*z^4 + 809*t^3*z^3 + 992*t^3*z^2 - 772*t^3*z + 32*t^3 + 333*t^2*z^4 - 509*t^2*z^3 - 88*t^2*z^2 + 108*t^2*z - 54*t*z^4 + 89*t*z^3 + 3*z^4 - 5*z^3
def pivotB (t z:R):=
  t^7*z^3 - 18*t^7*z^2 + 36*t^7*z + 8*t^7 - 13*t^6*z^3 + 236*t^6*z^2 - 220*t^6*z + 49*t^5*z^3 - 1006*t^5*z^2 + 184*t^5*z - 16*t^5 - 37*t^4*z^3 + 1576*t^4*z^2 + 184*t^4*z - 37*t^3*z^3 - 1006*t^3*z^2 - 220*t^3*z + 8*t^3 + 49*t^2*z^3 + 236*t^2*z^2 + 36*t^2*z - 13*t*z^3 - 18*t*z^2 + z^3
def cC0 (t:R):=
  8*t^6 - 12*t^5 - 40*t^4 - 12*t^3 + 8*t^2
def cC1 (t:R):=
  31*t^6 - 227*t^5 + 316*t^4 + 316*t^3 - 227*t^2 + 31*t
def cC2 (t:R):=
  6*t^6 - 78*t^5 + 330*t^4 - 516*t^3 + 330*t^2 - 78*t + 6
def cE0 (t:R):=
  -2*t^6 + 4*t^4 - 2*t^2
def cE1 (t:R):=
  -10*t^6 + 62*t^5 - 52*t^4 - 52*t^3 + 62*t^2 - 10*t
def cE2 (t:R):=
  3*t^6 - 54*t^5 + 333*t^4 - 756*t^3 + 333*t^2 - 54*t + 3
end RKCert.DIRK13FifthCalibration
