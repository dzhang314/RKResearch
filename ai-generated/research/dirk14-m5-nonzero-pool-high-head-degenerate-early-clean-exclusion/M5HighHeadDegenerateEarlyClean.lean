module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateEarlyClean

open Lean.Grind

theorem cleanHeadDifference {K : Type} [CommRing K] (b m V r : K)
    (head : m=b*V) :
    (b*V)*r-m*r=0 := by
  grind only

private theorem rightCancelZero {K : Type} [Field K]
    (a b : K) (b0 : b≠0) (h : a*b=0) : a=0 := by
  have inv : b*b⁻¹=1 := Field.mul_inv_cancel b0
  calc
    a = (a*b)*b⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

theorem fixedPencilValue {K : Type} [Field K] (P U a : K)
    (u : U≠0) (atRoot : P+a*U=0) :
    a= -P*U⁻¹ := by
  have inv : U*U⁻¹=1 := Field.mul_inv_cancel u
  calc
    a = (a*U)*U⁻¹ := by grind only
    _ = -P*U⁻¹ := by grind only

def cubic {K : Type} [CommRing K] (c0 c1 c2 x : K) : K :=
  x^3+c2*x^2+c1*x+c0

def pairQuotient {K : Type} [CommRing K] (c1 c2 x y : K) : K :=
  y^2+(x+c2)*y+x^2+c2*x+c1

theorem cubicDividedDifference {K : Type} [CommRing K] (c0 c1 c2 x y : K) :
    cubic c0 c1 c2 y-cubic c0 c1 c2 x=(y-x)*pairQuotient c1 c2 x y := by
  unfold cubic pairQuotient
  grind only

theorem distinctCubicPairSpecializes {K : Type} [Field K] (c0 c1 c2 x y : K)
    (hx : cubic c0 c1 c2 x=0) (hy : cubic c0 c1 c2 y=0) (hne : y≠x) :
    pairQuotient c1 c2 x y=0 := by
  have nz : y-x≠0 := by
    intro h
    exact hne (by grind only)
  have h := cubicDividedDifference c0 c1 c2 x y
  have hz : pairQuotient c1 c2 x y*(y-x)=0 := by grind only
  exact rightCancelZero _ _ nz hz

end RKResearch.DIRK14.M5HighHeadDegenerateEarlyClean

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarlyClean.fixedPencilValue
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarlyClean.cubicDividedDifference
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateEarlyClean.distinctCubicPairSpecializes
