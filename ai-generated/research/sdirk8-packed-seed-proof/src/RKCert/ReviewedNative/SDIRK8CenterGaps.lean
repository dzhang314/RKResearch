module

public import Mathlib.Algebra.Field.Defs

@[expose] public section

/-! The three scalar entries of the reflected primitive-minus-identity
gap on F and G, using a common denominator. No selector data. -/
namespace RKResearch.Certified.SDIRK8WordPackets

variable {K : Type*} [Field K]

def gapFF (z : K) : K :=
  ((-1632960+3810240*z-2487240*z^2+665910*z^3-84966*z^4+5439*z^5-168*z^6+2*z^7)) / 5040

def gapFG (z a : K) : K :=
  ((816480*z-1224720*z^2+563220*z^3-108612*z^4+9702*z^5-396*z^6+6*z^7) +
   a*(-1632960+2993760*z-1489320*z^2+293580*z^3-26250*z^4+1064*z^5-16*z^6)) / 5040

def gapGG (z a : K) : K :=
  ((-272160*z^2+294840*z^3-101304*z^4+14364*z^5-864*z^6+18*z^7) +
   a*(1632960*z-1905120*z^2+650160*z^3-87192*z^4+4872*z^5-96*z^6) +
   a^2*(-1632960+2177280*z-763560*z^2+102690*z^3-5712*z^4+112*z^5)) / 5040

end RKResearch.Certified.SDIRK8WordPackets
