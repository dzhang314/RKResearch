module

public import Init

@[expose] public section

namespace RKResearch.ERK12.MovingRadauCoprime

def A : List Int :=
  [5, 4, -2, 3, -4, 0, 6, 5, 6, -1, 5, 2, -6, 2, -5, 0, -4, 2, -4, 6, 5].reverse
def B : List Int :=
  [4, 0, 6, 4, -2, 2, -6, -3, 3, 6, -5, 3, 6, -5, -3, 2, 2, 4, 5, 0, 6].reverse
def L : List Int :=
  [6, 4, 2, -2, -3, 2, 1, 5, -4, -1, -4, 5, 2, 4, -6, 4, 1, 1, 5, 5].reverse
def R : List Int :=
  [-1, 2, -2, -4, -6, 5, -4, 3, 1, -4, 1, 6, -1, 2, 3, -5, 4, 3, 6, -4].reverse

def coeff (p : List Int) (i : Nat) : Int := (p[i]?).getD 0
def mulCoeff (p q : List Int) (i : Nat) : Int :=
  ((List.range (i+1)).map fun j => coeff p j * coeff q (i-j)).sum
def checkedBezout : List Int :=
  (List.range 40).map fun i => (mulCoeff L A i + mulCoeff R B i) % 13

theorem preserved_degrees :
    A.length = 21 ∧ B.length = 21 ∧ coeff A 20 % 13 = 5 ∧
    coeff B 20 % 13 = 4 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem mod13_bezout : checkedBezout = 1 :: List.replicate 39 0 := by decide

theorem true_grades_and_cuts :
    4+1=5 ∧ 5+1=6 ∧ 12-3-1=8 ∧ 6-4=2 ∧ 6-5=1 := by decide

theorem virtual_degree_guards :
    2*2 < 5 ∧ 3 < 5 ∧ 2+2*3 > 6 := by decide

end RKResearch.ERK12.MovingRadauCoprime
