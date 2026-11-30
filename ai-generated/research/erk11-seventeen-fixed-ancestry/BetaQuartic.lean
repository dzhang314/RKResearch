module

public import Init

@[expose] public section
namespace ERK11StepanovBeta
set_option maxRecDepth 2000
def conv (a b : List Int) (k : Nat) : Int :=
  (List.range (k+1)).foldl (fun w i => w + a[i]?.getD 0 * b[k-i]?.getD 0) 0
/-- In u=S-1, 40Q(S)=336(5u²-u)²+(28u-5)²+15. -/
theorem squareCoefficients :
  (List.range 5).map (fun k =>
    336 * conv [0,-1,5] [0,-1,5] k +
    conv [-5,28] [-5,28] k + (if k = 0 then 15 else 0)) =
  [40,-280,1120,-3360,8400] := by decide +kernel
/-- Translation from the signed powers of S to S-1. -/
theorem translatedCoefficients :
  ([330-1155+1540-924+210, -1155+2*1540-3*924+4*210,
    1540-3*924+6*210, -924+4*210, 210] : List Int) =
  [1,-7,28,-84,210] := by decide +kernel
/-- Multiply all exact fifth Beta moments by 69854400. -/
theorem betaFactors :
  ((69854400 : Int) = 330*42*5040) ∧
  ((69854400 : Int)*2 = 1155*3*40320) ∧
  ((69854400 : Int)*6*4 = 1540*3*362880) ∧
  ((69854400 : Int)*24*2 = 924*3628800) ∧
  ((69854400 : Int)*120 = 210*39916800) := by decide +kernel
end ERK11StepanovBeta
