module
public import Init

@[expose] public section

namespace ERK12.FiveHeadFixedPOutflow

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

theorem clearedMomentDeterminant (a b : Int) :
    det3 (10*(2*a-3*b)) (5*(3*a-4*b)) 10
      (5*a*(3*a-4*b)) (3*a*(4*a-5*b)) (5*b)
      (3*a^2*(4*a-5*b)) (2*a^2*(5*a-6*b)) (3*b^2) =
        30*a*(a-b)^2*(2*a^2-6*a*b+5*b^2) := by
  unfold det3
  grind

theorem twicePositiveFactor (a b : Int) :
    2*(2*a^2-6*a*b+5*b^2) = (2*a-3*b)^2+b^2 := by
  grind

theorem costs (j : Nat) (h : j ≤ 2) :
    2 + j ≤ 4 ∧ 3 + j ≤ 5 ∧ 2 + j + 7 ≤ 11 := by omega

theorem upperRawCut (r : Nat) (h : r + 6 + 3 ≤ 19) : r ≤ 10 := by omega

end ERK12.FiveHeadFixedPOutflow
