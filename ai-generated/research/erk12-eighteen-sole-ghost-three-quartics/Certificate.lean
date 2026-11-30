module

public import Init

@[expose] public section

namespace RKResearch.ERK12SoleGhostThreeQuartics

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def det4 (a b c d e f g h i j k l m n o p : Int) : Int :=
  a*det3 f g h j k l n o p -
  b*det3 e g h i k l m o p +
  c*det3 e f h i j l m n p -
  d*det3 e f g i j k m n o

def entryCheck (x y : Int) : Bool :=
  let k := 2*x-3
  let s := 2*k-2*(x-1)*(y-1)
  let a := det4 2 (2*x) 2 (y*y) 3 (3*x*x) 2 (y^3)
            k (-(k*k*x*x)) (2*(y-1)) 0 (4*k) (4*k*x^3) s (k*y^4)
  let b := det3 3 (3*x*x) 2 k (-(k*k*x*x)) (2*(y-1)) (4*k) (4*k*x^3) s
  (a == 12*k*x*y*y*(x-1)*(y-1)*(x-y)^2) &&
  (b == 12*k*x*x*(x-1)*(x-3*y+x*y))

theorem bidegreeSufficientGrid :
    (List.range 12).all (fun x => (List.range 11).all
      (fun y => entryCheck (Int.ofNat x) (Int.ofNat y))) = true := by decide

end RKResearch.ERK12SoleGhostThreeQuartics

#print axioms RKResearch.ERK12SoleGhostThreeQuartics.bidegreeSufficientGrid
