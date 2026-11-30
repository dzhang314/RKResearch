module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.QuietReverseQuadratic

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (f : List Int) : List Int :=
  ((f.map (· % 13)).reverse.dropWhile (· == 0)).reverse

def a : List Int := [6,5,9,7,6,5,10,5,0,7]
def b : List Int := [2,6,2,8,0,7,1,9,6,6,8]

theorem quotientNoRoot :
    a.length = 10 ∧ b.length = 11 ∧ a.getLastD 0 = 7 ∧ b.getLastD 0 = 8 ∧
    modP (addP (mulP [3,3,8,9,8,9,0,3,12] a)
      (mulP [11,9,8,8,12,7,2,9] b)) = [1] := by decide

theorem paidUpperAdvance :
    4+7 = 11 ∧ max (2+1) (2+1) = 3 ∧
    max (3+1) (3+1) = 4 ∧ 5+4 = 9 ∧ 2+5-1=6 := by decide

end RKCert.Research.ERK12.QuietReverseQuadratic
