module

public import Init

@[expose] public section
namespace RKCert.DIRK13VerticalFifth
variable {R : Type u} [Lean.Grind.CommRing R]
def aCore (t z : R) :=
  -5*t^3*z^2 - 10*t^3*z + 60*t^3 + 3*t^2*z^3 + 35*t^2*z^2 - 100*t^2*z + 60*t^2 - 18*t*z^3 + 35*t*z^2 - 10*t*z + 3*z^3 - 5*z^2
def aCoreD (t z : R) :=
  -10*t^3*z - 10*t^3 + 9*t^2*z^2 + 70*t^2*z - 100*t^2 - 54*t*z^2 + 70*t*z - 10*t + 9*z^2 - 10*z
def bCore (t z : R) :=
  t^3*z^2 - 16*t^3*z + 24*t^3 - t^2*z^2 + 32*t^2*z + 24*t^2 - t*z^2 - 16*t*z + z^2
def bCoreD (t z : R) :=
  2*t^3*z - 16*t^3 - 2*t^2*z + 32*t^2 - 2*t*z - 16*t + 2*z
def cCore (t z : R) :=
  6*t^6*z^2 + 31*t^6*z + 8*t^6 - 78*t^5*z^2 - 227*t^5*z - 12*t^5 + 330*t^4*z^2 + 316*t^4*z - 40*t^4 - 516*t^3*z^2 + 316*t^3*z - 12*t^3 + 330*t^2*z^2 - 227*t^2*z + 8*t^2 - 78*t*z^2 + 31*t*z + 6*z^2
def cCoreD (t z : R) :=
  12*t^6*z + 31*t^6 - 156*t^5*z - 227*t^5 + 660*t^4*z + 316*t^4 - 1032*t^3*z + 316*t^3 + 660*t^2*z - 227*t^2 - 156*t*z + 31*t + 12*z
def eCore (t z : R) :=
  3*t^6*z^2 - 10*t^6*z - 2*t^6 - 54*t^5*z^2 + 62*t^5*z + 333*t^4*z^2 - 52*t^4*z + 4*t^4 - 756*t^3*z^2 - 52*t^3*z + 333*t^2*z^2 + 62*t^2*z - 2*t^2 - 54*t*z^2 - 10*t*z + 3*z^2
def eCoreD (t z : R) :=
  6*t^6*z - 10*t^6 - 108*t^5*z + 62*t^5 + 666*t^4*z - 52*t^4 - 1512*t^3*z - 52*t^3 + 666*t^2*z + 62*t^2 - 108*t*z - 10*t + 6*z
end RKCert.DIRK13VerticalFifth
