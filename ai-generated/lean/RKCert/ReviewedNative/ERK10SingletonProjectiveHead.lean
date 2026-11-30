module

public import Init

@[expose] public section

namespace RKResearch.ERK10SingletonProjectiveHead

open Lean.Grind

variable {K : Type} [CommRing K]

def det3 (a b c d e f g h i : K) : K :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def eTerm (q y : K) := q*y-3*q-y+4
def dTerm (q : K) := 3-2*q

theorem minor123 (q y : K) :
    det3 2 (2*q) 2 3 (3*q^2) 2 (4*dTerm q) (4*dTerm q*q^3) (2*eTerm q y) =
      4*q*(q-1)*(-4*q^2+3*q*y+5*q-3*y) := by
  unfold det3 dTerm eTerm
  grind only

theorem minor124 (q y : K) :
    det3 2 (2*q) 2 3 (3*q^2) 2 (dTerm q) (q^2*(dTerm q)^2) (-2*(y-1)) =
      -4*q*(q-1)*(-2*q^2+q+3*y) := by
  unfold det3 dTerm
  grind only

theorem minor234 (q y : K) :
    det3 3 (3*q^2) 2 (4*dTerm q) (4*dTerm q*q^3) (2*eTerm q y)
      (dTerm q) (q^2*(dTerm q)^2) (-2*(y-1)) =
      12*dTerm q*q^2*(q-1)*(q*y+q-3*y) := by
  unfold det3 dTerm eTerm
  grind only

theorem augmented (q y : K) :
    let d := dTerm q
    let e := eTerm q y
    (-(y^2)*det3 3 (3*q^2) 2 (4*d) (4*d*q^3) (2*e)
      d (q^2*d^2) (-2*(y-1))
    +y^3*det3 2 (2*q) 2 (4*d) (4*d*q^3) (2*e)
      d (q^2*d^2) (-2*(y-1))
    -(d*y^4)*det3 2 (2*q) 2 3 (3*q^2) 2 d (q^2*d^2) (-2*(y-1)) =
      12*d*q*y^2*(y-q)^2*(q-1)*(y-1)) := by
  dsimp [det3,dTerm,eTerm]
  grind only

theorem maskEliminate (q y : K)
    (a : -4*q^2+3*q*y+5*q-3*y=0) (b : -2*q^2+q+3*y=0) :
    q*(2*q-3)*(q-2)=0 := by
  grind only

end RKResearch.ERK10SingletonProjectiveHead

#print axioms RKResearch.ERK10SingletonProjectiveHead.augmented
#print axioms RKResearch.ERK10SingletonProjectiveHead.maskEliminate
