module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.StationaryRankOneUnit

theorem localRankOnePair (n d a b : Nat)
    (support : 2 ≤ n) (hyperplane : n ≤ d+1)
    (signs : a+b=n) (positive : d ≤ a) (negative : d ≤ b) :
    n=2 := by omega

theorem childGrade (child root : Nat) (edge : child < root) (cap : root ≤ 11) :
    child ≤ 10 := by omega

theorem terminalTwoStep (ell u v : Int) (hne : ell ≠ 0)
    (path : ell*u*v=0) (entry : v ≠ 0) :
    u=0 := by
  rcases Int.mul_eq_zero.mp path with h | h
  · exact (Int.mul_eq_zero.mp h).resolve_left hne
  · exact False.elim (entry h)

theorem oppositeSameClock (a b y : Int) (hy : y ≠ 0)
    (balance : -a*y + -b*y=0) : a+b=0 := by
  have key : (-(a+b))*y=0 := by grind
  have h := (Int.mul_eq_zero.mp key).resolve_right hy
  omega

end RKCert.Research.ERK12.StationaryRankOneUnit
