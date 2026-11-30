module

public import Init

@[expose] public section

namespace RKResearch.ERK12LocalizedReverse

open Lean
set_option maxHeartbeats 0

def minorOne {R : Type u} [Grind.CommRing R] (x y z : R) : R :=
  3*x*y-3*x*z-5*y*z+4*z*z

def minorTwo {R : Type u} [Grind.CommRing R] (x y z : R) : R :=
  3*x*y+y*z-2*z*z

def coeff {R : Type u} [Grind.CommRing R] (x y z v : R) :
    (R × R × R) × (R × R × R) × (R × R × R) :=
  let h := 3*y-2*z
  ((4*y, 6*z*(z-y), x*x*(3*y-2*x)*v),
   (4*(h*y*y+y*(y-z)*(x-y)), 4*h*z*(z*z-y*y), h*x*x*(2*y*y-x*x)*v),
   (-4*y*y*h-8*y*y*(x-y), 2*h*(z*z*(2*z-3*y)+y*y*z), -y*y*h*x*x*v))

theorem clearedMinors {R : Type u} [Grind.CommRing R] (x y z v : R) :
    let ((a,b,_),(d,e,_),(g,i,_)) := coeff x y z v
    a*e-d*b = 8*y*z*(y-z)*minorOne x y z ∧
    a*i-g*b = -16*y*z*(y-z)*minorTwo x y z := by
  unfold coeff minorOne minorTwo
  dsimp
  constructor <;> grind only

theorem exactExceptionalFactor {R : Type u} [Grind.CommRing R] (x y z : R) :
    3*y*minorOne x y z-(3*y-3*z)*minorTwo x y z =
      -3*z*(2*y-z)*(3*y-2*z) := by
  unfold minorOne minorTwo
  grind only

theorem clearedAugmented {R : Type u} [Grind.CommRing R] (x y z v : R) :
    let ((a,b,c),(d,e,f),(g,i,j)) := coeff x y z v
    a*(e*j-f*i)-b*(d*j-f*g)+c*(d*i-e*g) =
      -48*v*x*x*y*y*z*(x-y)*(x-z)^2*(y-z)*(3*y-2*z) := by
  unfold coeff
  dsimp
  grind only

def roots : List Int := [52,81,91,101,130]
def D (x : Int) : Int := (-1+x*(20+x*(-120+x*(300+x*(-330+132*x))))) % 181
def labels : List Int := [1,52,81,91,101,130,106]

theorem fixedRatioLabels :
    roots.Nodup ∧ roots.map D = [0,0,0,0,0] ∧
    (12 * 106 : Int) % 181 = 5 ∧ (2 * 91 : Int) % 181 = 1 ∧
    labels.Nodup ∧ labels.all (· != 0) = true ∧
    (labels.flatMap fun a => (labels.filter fun b => (2*a)%181 == b).map
      fun b => (a,b)) = [(91,1)] := by decide

end RKResearch.ERK12LocalizedReverse

#print axioms RKResearch.ERK12LocalizedReverse.clearedMinors
#print axioms RKResearch.ERK12LocalizedReverse.exactExceptionalFactor
#print axioms RKResearch.ERK12LocalizedReverse.clearedAugmented
#print axioms RKResearch.ERK12LocalizedReverse.fixedRatioLabels
