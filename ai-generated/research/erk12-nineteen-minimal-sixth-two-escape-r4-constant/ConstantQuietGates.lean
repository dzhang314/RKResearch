module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ConstantQuietGates

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (f : List Int) : List Int :=
  ((f.map (· % 13)).reverse.dropWhile (· == 0)).reverse

def ra : List Int := [5,6,3,1,9,6,11,10,10,4,2,2,6,3,10,8]
def rb : List Int := [0,4,7,7,9,3,9,7,2,0,12,3,11,2,7,6,3]
def a16 : List Int := [1,11,11,2,1,8,5,8,12,1,12,3,0,9,2,5,7]
def h14 : List Int := [0,0,6,9,4,12,3,2,2,9,9,6,8,9,1]
def u51 : List Int := [2,4,3,1,5,10,9,10,8,7,12,5,0,3,0,11]

set_option maxHeartbeats 3000000 in
theorem rawNoRoot :
    modP (addP (mulP [8,7,5,6,9,10,3,3,0,7,8,1,0,7,7,11] ra)
      (mulP [2,3,8,4,12,0,12,4,2,4,3,4,3,12,1] rb)) = [1] := by decide

set_option maxHeartbeats 3000000 in
theorem weightedNoRoot :
    modP (addP (mulP [10,2,8,10,9,4,0,12,0,5,10,1,2,9,9,3] h14)
      (mulP [1,2,11,0,2,11,11,5,10,0,0,7,1,7] a16)) = [1] ∧
    modP (addP (mulP [1,5,10,2,7,6,11,12,5,1,9,8,1,6,1,1] u51)
      (mulP [12,10,1,3,5,12,8,5,3,5,2,12,11,3,4] a16)) = [1] := by decide

theorem actualCosts :
    3+3=6 ∧ 3+2=5 ∧ 5+1=6 ∧ 4+7=11 ∧ 4+4=8 ∧ 7+4=11 := by decide

end RKCert.Research.ERK12.ConstantQuietGates
