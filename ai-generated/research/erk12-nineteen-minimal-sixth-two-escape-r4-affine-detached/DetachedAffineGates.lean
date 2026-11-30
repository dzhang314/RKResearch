module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.DetachedAffineGates

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (f : List Int) : List Int :=
  ((f.map (· % 19)).reverse.dropWhile (· == 0)).reverse

def a12 : List Int := [14,11,10,15,0,13,17,5,17,14,9,12,13]
def m10 : List Int := [13,6,15,10,18,13,15,10,18,11,4]
def rem52 : List Int := [11,13,9,1,15,7,18,1,18,3,3,5]

set_option maxHeartbeats 3000000 in
theorem unitLastNoRoot :
    modP (addP (mulP [2,14,4,10,5,10,3,0,10,3,14,3] m10)
      (mulP [5,8,0,9,2,9,14,14,3,2] a12)) = [1] ∧
    modP (addP (mulP [10,7,7,17,13,13,17,0,5,12,16,2] rem52)
      (mulP [18,5,15,0,6,14,12,12,3,5,8] a12)) = [1] := by decide

theorem trueUpperCosts :
    2+1=3 ∧ 3+1=4 ∧ 4+1=5 ∧ 5+6=11 ∧
    4+7=11 ∧ 3+8=11 := by decide

end RKCert.Research.ERK12.DetachedAffineGates
