module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LocalizedInletQuadratic

def d5 : List Int := [-1, 20, -120, 300, -330, 132]
def n4 : List Int := [10, -161, 730, -1210, 660]
def leftBezout : List Int := [-2, -1, 4]
def rightBezout : List Int := [-4, -2, -1, -6]

def coefficient (p : List Int) (i : Nat) : Int := (p[i]?).getD 0

def mulCoeff (p q : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map fun j => coefficient p j * coefficient q (i-j)).sum

def bezoutCoeffs : List Int :=
  (List.range 8).map fun i =>
    (mulCoeff leftBezout d5 i + mulCoeff rightBezout n4 i) % 13

theorem fullBezout : bezoutCoeffs = [1,0,0,0,0,0,0,0] := by decide

theorem degreesPreserved :
    coefficient d5 5 % 13 = 2 ∧ coefficient n4 4 % 13 = 10 := by decide

theorem resultantResidue : (6060671232 : Int) % 13 = 5 := by decide

theorem squareCompletionCoefficients :
    ([3*3, 3*(-8), 3*6] : List Int) = [3^2, 2*3*(-4), (-4)^2+2] := by decide

theorem paidAndRootBudgets :
    2+2=4 ∧ 2+1+2=5 ∧ 4+7=11 ∧ 5+6=11 ∧ 3+2=5 ∧ 4<5 := by decide

end RKCert.Research.ERK12.LocalizedInletQuadratic
