module

public import Init

@[expose] public section

namespace RKResearch.ERK10GaussFiveNoDouble

open Lean.Grind
variable {K : Type} [CommRing K]

def gauss (x : K) := 252*x^5-630*x^4+560*x^3-210*x^2+30*x-1

theorem bezout (x : K) :
    (-626088960*x^4+626330880*x^3-199570560*x^2+20664000*x-482368)*gauss x
    +(19565280*x^4-44029440*x^3+32740680*x^2-8612100*x+442049)*gauss (2*x) =
      40319 := by
  unfold gauss
  grind only

end RKResearch.ERK10GaussFiveNoDouble

#print axioms RKResearch.ERK10GaussFiveNoDouble.bezout
