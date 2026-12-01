module
public import Init

@[expose] public section

namespace ERK12.AffineSeventhActive

def coeff (p : List Int) (i : Nat) : Int := p[i]?.getD 0

-- After X/t dilation and clearing common integer denominators:
def h5 : List Int := [0,0,0,-80,60,-12]
def h6 : List Int := [0,0,0,0,-60,48,-10]
def r5 : List Int := [0,0,0,0,-10,3]

theorem primitiveShape :
    (List.range 7).all (fun i =>
      6*coeff h6 i == 5*coeff (0::h5) i - 4*coeff r5 i) = true :=
  by decide

-- Discriminant of 3X²−15X+20 at t=1.
theorem discriminant : ((-15 : Int)*(-15)-4*3*20) = -15 :=
  by decide

end ERK12.AffineSeventhActive
