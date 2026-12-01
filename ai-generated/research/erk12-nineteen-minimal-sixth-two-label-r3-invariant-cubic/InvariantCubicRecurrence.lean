module

public import Init

@[expose] public section

namespace RKResearch.ERK12.InvariantCubicRecurrence

def coef (f : List Int) (i : Nat) : Int := (f[i]?).getD 0
def prodPoly (f g : List Int) : List Int :=
  (List.range (f.length+g.length-1)).map fun i =>
    ((List.range (i+1)).map fun j => coef f j * coef g (i-j)).sum

theorem zero_fourth_factors :
    ([ [0,1],[-1,1],[1,1],[1,1],[2,1],[1,2] ].foldl prodPoly [1]
      = [0,-2,-7,-5,5,7,2]) ∧
    ([ [0,0,0,0,1],[-1,1],[2,1],[1,2] ].foldl prodPoly [1]
      = [0,0,0,0,-2,-3,3,2]) := by decide

theorem two_successive_moment_marks (x a b : Int)
    (h3 : 3*(x-a)+b=0) (h4 : 4*(x-a)+b=0) : x=a := by omega

theorem three_roots_of_final_quadratic (x y z : Int)
    (h3 : 9*x+3*y+z=0) (h4 : 16*x+4*y+z=0)
    (h5 : 25*x+5*y+z=0) : x=0 ∧ y=0 ∧ z=0 := by omega

theorem exact_input_grades :
    3+1=4 ∧ 4+1=5 ∧ 5+1=6 ∧ 3+4+4=11 ∧ 3+3+4≤11 := by decide

theorem requisite_retained_chronology (m : Nat) (hm : m≤3) :
    9≤19-m ∧ (1+2+6=9) := by omega

end RKResearch.ERK12.InvariantCubicRecurrence
