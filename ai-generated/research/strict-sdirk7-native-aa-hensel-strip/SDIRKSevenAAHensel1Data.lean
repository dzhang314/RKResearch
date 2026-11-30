module
public import Init.Data.Rat

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Literal NEGATIVE lower coefficients of a small monic factor. Rows
are ascending in the root and in the Taylor parameter. -/
def hensel1NegLower : List (List Rat) := [
  [mkRat (0) 1, mkRat (0) 1, mkRat (-320) 239, mkRat (-12574080) 13651919, mkRat (655562384320) 2339433795597, mkRat (242808195246579200) 133630797838296237],
  [mkRat (0) 1, mkRat (-640) 239, mkRat (-8628480) 13651919, mkRat (-660373841600) 2339433795597, mkRat (101211607015770560) 133630797838296237, mkRat (3040592882908656433280) 17810624541083078491913]]

end RKResearch.Certified.MixedResidue.AAFour
end
