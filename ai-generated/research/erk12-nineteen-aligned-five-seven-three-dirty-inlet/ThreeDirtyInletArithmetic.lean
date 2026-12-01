module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedThreeDirtyInlet

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun k =>
    ((List.range (k+1)).map (fun i => coeff a i * coeff b (k-i))).sum)

def deriv (a : List Int) : List Int :=
  (List.range (a.length-1)).map (fun i => Int.ofNat (i+1) * coeff a (i+1))

def P : List Int := [3,-12,10]
def Q : List Int := [135,-570,945,-708,200]

theorem truePrimitiveCoefficients :
    deriv (0 :: 0 :: Q) =
      ((mul [0,1] (mul [-1,1] (mul [-3,4] P))).map (fun x => 30*x)) ∧
    deriv (mul [0,0,1] (mul (mul [-1,1] [-1,1]) [-3,4])) =
      ((mul [0,1] (mul [-1,1] P)).map (fun x => 2*x)) := by decide

theorem strictlyPositiveSquareCoefficients :
    (Q.map (fun x => 5350*x)) =
      ((List.range 5).map (fun i =>
        107*coeff (mul [78,-177,100] [78,-177,100]) i +
        3*coeff (mul [-148,107] [-148,107]) i +
        if i = 0 then 5550 else 0)) := by decide

theorem trueAdvanceCaps : 3+2=5 ∧ 2+2+1=5 ∧ 3+2+1=6 := by decide

end RKResearch.ERK12.AlignedThreeDirtyInlet
