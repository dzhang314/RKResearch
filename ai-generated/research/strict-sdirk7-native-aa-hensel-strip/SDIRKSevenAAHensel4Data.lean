module
public import Init.Data.Rat

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Literal NEGATIVE lower coefficients of a small monic factor. Rows
are ascending in the root and in the Taylor parameter. -/
def hensel4NegLower : List (List Rat) := [
  [mkRat (0) 1, mkRat (1) 160, mkRat (974) 3025, mkRat (234271113913) 3748096000, mkRat (555984950662462881) 36281569280000],
  [mkRat (0) 1, mkRat (617) 880, mkRat (76021619) 1064800, mkRat (628097623063403) 41229056000, mkRat (63326041307496894627) 15963890483200]]

end RKResearch.Certified.MixedResidue.AAFour
end
