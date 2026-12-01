module
public import Init

@[expose] public section

namespace ERK12.AffineTenthDonor

def coeff (p : List Int) (i : Nat) : Int := p[i]?.getD 0

-- After X/t dilation, 60 times the indicated scalar profiles.
def h5 : List Int := [0,0,0,-80,60,-12]
def h6 : List Int := [0,0,0,0,-60,48,-10]
def jh5 : List Int := [0,0,0,0,-20,12,-2]

theorem primitiveCoefficients :
    (List.range 6).all (fun i =>
      (Int.ofNat (i+1))*coeff jh5 (i+1) == coeff h5 i) = true := by decide

theorem integrationByParts :
    (List.range 7).all (fun i =>
      coeff h6 i + coeff jh5 i == coeff (0 :: h5) i) = true := by decide

-- X²-6X+10=(X-3)²+1, the real strict nonzero factor used in the lift.
theorem positiveQuadraticCoefficients :
    (([10,-6,1] : List Int) == [(-3)*(-3)+1,(-3)+(-3),1]) = true := by decide

-- Constant and linear coefficients in S=z+w after a=2B, zw=0,
-- in the dimensionless variable (X/t).
theorem zeroShape :
    (([(6*2+8)*5-(2+1)*20,-(6*2+8)] : List Int) == [40,-20]) = true :=
  by decide

theorem quadraticDifference :
    (List.range 3).all (fun i =>
      coeff [20,-15,3] i - 3*coeff [10,-6,1] i == coeff [-10,3] i) =
      true := by decide

end ERK12.AffineTenthDonor
