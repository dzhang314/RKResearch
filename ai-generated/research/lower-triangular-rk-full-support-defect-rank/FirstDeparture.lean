module

public import Init.Grind

namespace RKResearch.Portable.FullSupportDefectRank

public theorem cubicPivot (g x : Int) :
    3*g*x^2 + 3*g^2*(x-g) - x^3 =
      (g+x)*(4*g*x - 2*g^2 - x^2) + g^2*(x-g) := by
  grind

public theorem twoHeights (a b : Int) :
    (4*a - 2 - a^2) - (4*b - 2 - b^2) = (a-b)*(4-a-b) := by
  grind

public theorem shiftToN (g h nh n2h nh2 : Int) :
    2*(g^3 + 3*g^2*h + g*h^2 + 2*g*nh + nh2) -
      (g^3 + 3*g^2*h + 3*g*nh + n2h) -
      (g+h)*(g^2 + 2*g*h + nh) =
      2*nh2 - n2h - h*nh := by
  grind

end RKResearch.Portable.FullSupportDefectRank

#print axioms RKResearch.Portable.FullSupportDefectRank.cubicPivot
#print axioms RKResearch.Portable.FullSupportDefectRank.twoHeights
#print axioms RKResearch.Portable.FullSupportDefectRank.shiftToN
