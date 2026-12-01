module
public import Init

@[expose] public section

namespace ERK12.AffineCubicCommute

def coeff (p : List Int) (i : Nat) : Int := p[i]?.getD 0

def productCoeff (p q : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl (fun s j => s + coeff p j * coeff q (i-j)) 0

def h5 : List Int := [0,0,0,-80,60,-12]
def h6 : List Int := [0,0,0,0,-60,48,-10]
def d5 : List Int := [0,0,0,140,-115,24]

-- Coefficients in X/t, cleared by 60 after dividing the model by t³.
theorem modelCancellation :
    (List.range 7).all (fun i =>
       6 * coeff h6 i + 4 * coeff d5 i + 7 * coeff h5 i ==
       5 * coeff (0 :: h5) i) = true := by decide

def rowEightAffine12 : List Int := [42,-15,-3]
def originalCubic : List Int := [0,0,2,-1]
def rowEightRemainder12 : List Int := [0,0,0,-20,15,-3]
def rowEightMask12 : List Int := [0,0,84,-92,24]

theorem affineFactor :
    (List.range 3).all (fun i =>
      coeff rowEightAffine12 i == 3 * productCoeff [2,-1] [7,1] i) = true :=
  by decide

theorem eighthLiteralMismatch :
    (List.range 6).all (fun i =>
       productCoeff rowEightAffine12 originalCubic i + coeff rowEightRemainder12 i ==
          coeff rowEightMask12 i) = true := by decide

end ERK12.AffineCubicCommute
