module

import Init

namespace RKResearch.ERK12SoleGhostRationalPoles

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def coeff (l : List Int) (i : Nat) : Int := l[i]?.getD 0
def add (a b : List Int) : List Int :=
  (List.range (max a.length b.length)).map (fun i => coeff a i + coeff b i)
def mul (a b : List Int) : List Int :=
  (List.range (a.length + b.length - 1)).map fun n =>
    (List.range (n+1)).foldl (fun s i => s+coeff a i*coeff b (n-i)) 0
def bezout (p : Int) (a b f g : List Int) : List Int :=
  (add (mul a f) (mul b g)).map (fun x => x % p)

def E : List Int := [1,-14,56,-84,42]
def Eshift : List Int := [562,-2464,3920,-2688,672]
def D : List Int := [-1,20,-120,300,-330,132]

theorem quarticShift :
    (coeff E 4 % 11, coeff Eshift 4 % 11) = (9,1) ∧
      bezout 11 [-3,-3] [4,5] E Eshift = 1::List.replicate 5 0 := by decide

theorem adjacentFixed :
    (coeff D 5 % 13, coeff E 4 % 13) = (2,3) ∧
      bezout 13 [-3,-4,4,6] [-2,2,-6,-5,-4] D E = 1::List.replicate 8 0 := by decide

def h : List Int :=
  [-9,5,-3,4,7,-2,3,1,-8,-8,-8,0,-2,5,4,-9,-5,6,-9,-1,6,-3,3,1,4]
def j : List Int :=
  [3,-5,-5,-4,7,2,6,-7,7,-8,3,6,3,0,1,0,9,-1,8,7,0,-4,3,5,7,-5,3,-9,-6,4,
   0,-9,-5,8,4,-5,-1,-9,1,9,7,6,3,-1,-3,-3,-1,-1,-4,8,8,-9,-9,-5,-4,-7,-5]
def invH : List Int :=
  [2,4,7,6,-6,-9,-3,0,3,-6,3,-5,0,-8,5,-6,0,1,8,-5,-1,1,2,-6,8,0,4,-6,-7,-6,-3,
   8,-2,8,-2,-1,-9,9,-7,-7,7,9,-6,8,0,-2,3,8,8,0,4,-8,5,8,3,1]
def invJ : List Int :=
  [0,-4,-3,-4,9,-2,5,1,6,-5,-2,1,-1,4,-4,-1,3,-5,-4,0,-3,2,3,-3]

theorem projectionBezout :
    (h.length,j.length,coeff h 24 % 19,coeff j 56 % 19)=(25,57,4,14) ∧
      bezout 19 invH invJ h j = 1::List.replicate 79 0 := by decide

end RKResearch.ERK12SoleGhostRationalPoles

#print axioms RKResearch.ERK12SoleGhostRationalPoles.quarticShift
#print axioms RKResearch.ERK12SoleGhostRationalPoles.adjacentFixed
#print axioms RKResearch.ERK12SoleGhostRationalPoles.projectionBezout
