module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ZeroCubicUpperGate

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (f : List Int) : List Int :=
  ((f.map (· % 29)).reverse.dropWhile (· == 0)).reverse

def q29 : List Int := [2,24,6,11]
def v29 : List Int := [9,24,22,7]

theorem degreePreservingUpper :
    q29.length = 4 ∧ v29.length = 4 ∧
    (q29.getLastD 0)%29 != 0 ∧ (v29.getLastD 0)%29 != 0 ∧
    modP (addP (mulP [18,6,3] q29) (mulP [9,4,16] v29)) = [1] := by decide

theorem zeroFitCosts :
    3+2=5 ∧ 1+1=2 ∧ 3+1+1=5 ∧ 5+1=6 ∧ 4+7=11 := by decide

end RKCert.Research.ERK12.ZeroCubicUpperGate
