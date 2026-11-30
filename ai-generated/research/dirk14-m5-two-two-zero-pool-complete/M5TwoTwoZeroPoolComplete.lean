module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5TwoTwoZeroPoolComplete

open Lean.Grind

variable {R : Type} [CommRing R]

theorem insideVariationForcesFactor (a m u v : R)
    (u1 : u=a+m*u) (v1 : v=a+m*v) :
    (m-1)*(u-v)=0 := by
  grind only

theorem exteriorVariationForcesFactor (a m u v : R)
    (u1 : a+m*u=0) (v1 : a+m*v=0) :
    m*(u-v)=0 := by
  grind only

theorem twoSidedEscapeCleared (a b m u v r s : R)
    (i1 : u=a+m*u) (i2 : v=a+m*v)
    (o1 : b+m*r=0) (o2 : b+m*s=0) :
    (u-v)*(r-s)=0 := by
  have p := insideVariationForcesFactor a m u v i1 i2
  have q := exteriorVariationForcesFactor b m r s o1 o2
  have pp := congrArg (fun x : R => x*(r-s)) p
  have qq := congrArg (fun x : R => (u-v)*x) q
  grind only

theorem trueGradeBudget :
    (4:Nat)+4=8 ∧ 3+5=8 ∧ 4+5=9 ∧
    5+1=6 ∧ 6+1=7 ∧ 7-2=5 := by decide

end RKResearch.DIRK14.M5TwoTwoZeroPoolComplete

#print axioms RKResearch.DIRK14.M5TwoTwoZeroPoolComplete.insideVariationForcesFactor
#print axioms RKResearch.DIRK14.M5TwoTwoZeroPoolComplete.twoSidedEscapeCleared
