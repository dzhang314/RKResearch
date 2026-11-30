module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OneOneNonidentity

open Lean.Grind

def coeff (a b : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl
    (fun acc j => acc + (a[j]?.getD 0)*(b[i-j]?.getD 0)) 0

def check (m : Int) (u v : List Int) : List Int :=
  let d : List Int := [1,-27,225,-825,1485,-1287,429]
  let h : List Int := [64,-864,3600,-6600,5940,-2574,429]
  (List.range 12).map (fun i => (coeff u d i + coeff v h i)%m)

theorem noHalfMod101 :
    check 101 [78,0,96,29,81,53] [13,79,69,78,63,48] =
      [1,0,0,0,0,0,0,0,0,0,0,0] := by decide

theorem noHalfMod103 :
    check 103 [97,69,18,45,37,57] [50,55,19,20,101,46] =
      [1,0,0,0,0,0,0,0,0,0,0,0] := by decide

variable {K : Type} [CommRing K]

theorem firstNodalPrimitive (a u : K) :
    3*a^4-4*(a+u)*a^3+6*a*u*a^2=a^3*(2*u-a) := by grind only

theorem shiftedNodalPrimitive (a u : K) :
    12*a^5-15*(a+u)*a^4+20*a*u*a^3=a^4*(5*u-3*a) := by grind only

theorem squarePrimitive (a y : K) :
    y^4-2*a*y^3+a^2*y^2=y^2*(y-a)^2 := by grind only

end RKResearch.DIRK14.M5.OneOneNonidentity

#print axioms RKResearch.DIRK14.M5.OneOneNonidentity.noHalfMod101
#print axioms RKResearch.DIRK14.M5.OneOneNonidentity.noHalfMod103
#print axioms RKResearch.DIRK14.M5.OneOneNonidentity.firstNodalPrimitive
#print axioms RKResearch.DIRK14.M5.OneOneNonidentity.shiftedNodalPrimitive

#print axioms RKResearch.DIRK14.M5.OneOneNonidentity.squarePrimitive
