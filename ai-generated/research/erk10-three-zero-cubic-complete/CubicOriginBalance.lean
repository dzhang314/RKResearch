module

public import Init

@[expose] public section

namespace RKCert.ERK10ThreeZeroCubicOriginBalance

def coeff (l : List Int) (i : Nat) : Int := l[i]?.getD 0
def prodCoeff (a b : List Int) (k : Nat) : Int :=
  (List.range (k + 1)).foldl (fun s i => s + coeff a i * coeff b (k-i)) 0

def a8 : List Int := [8,8,7,6,7,3,10,1,6]
def res : List Int := [4,4,5,2,7,5,10,10]
def u : List Int := [7,0,10,9,10,7,10]
def v : List Int := [0,8,1,1,3,2,3,5]

-- Coefficient table of the Bezout identity, both products have degree ≤14.
theorem modElevenBezout :
    (List.range 15).map (fun i => (prodCoeff a8 u i + prodCoeff res v i) % 11) =
      [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  decide

end RKCert.ERK10ThreeZeroCubicOriginBalance
