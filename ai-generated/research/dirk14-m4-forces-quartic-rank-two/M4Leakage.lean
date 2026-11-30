module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4.Leakage
open Lean.Grind
variable {K : Type} [CommRing K]

def D (x : K) :=
  1-27*x+225*x^2-825*x^3+1485*x^4-1287*x^5+429*x^6

def L7 (x : K) :=
  -1+56*x-756*x^2+4200*x^3-11550*x^4+16632*x^5-12012*x^6+3432*x^7

def H8 (x : K) :=
  14*x-336*x^2+2520*x^3-8400*x^4+13860*x^5-11088*x^6+3432*x^7

def H9 (x : K) :=
  -12*x+210*x^2-1120*x^3+2520*x^4-2520*x^5+924*x^6

def bezoutA (x : K) :=
  -20020*x^5+50050*x^4-45276*x^3+17864*x^2-2888*x+135

def bezoutB (x : K) :=
  160160*x^6-480480*x^5+543928*x^4-287056*x^3+70116*x^2-6668*x+140

theorem h8Identity (x : K) : H8 x-2*x*L7 x=16*x*(1-x)*D x := by
  unfold H8 L7 D
  grind only

theorem h9Identity (x : K) : 3*H9 x-(13*x-10)*H8 x=104*x*(1-x)*D x := by
  unfold H9 H8 D
  grind only

theorem bezout (x : K) : bezoutA x*L7 x+bezoutB x*D x=5 := by
  unfold bezoutA L7 bezoutB D
  grind only

theorem twoNodeDet (a b : K) (ha : D a=0) (hb : D b=0) :
    3*(H8 a*H9 b-H9 a*H8 b)=13*(b-a)*H8 a*H8 b := by
  have eA := h9Identity a
  have eB := h9Identity b
  rw [ha] at eA
  rw [hb] at eB
  have eA' : 3*H9 a=(13*a-10)*H8 a := by grind only
  have eB' : 3*H9 b=(13*b-10)*H8 b := by grind only
  calc
    _ = H8 a*(3*H9 b)-(3*H9 a)*H8 b := by grind only
    _ = _ := by rw [eA', eB']; grind only

theorem twoLeakageCoeffsZero (a b s t : K)
    (cancel : ∀ (r u : K), r ≠ 0 → r*u=0 → u=0)
    (ha : D a=0) (hb : D b=0) (hh : H8 a≠0)
    (hd : 13*(b-a)*H8 a*H8 b ≠ 0)
    (hs : s*H8 a+t*H9 a=0) (ht : s*H8 b+t*H9 b=0) : s=0 ∧ t=0 := by
  have e : (13*(b-a)*H8 a*H8 b)*t=0 := by
    rw [← twoNodeDet a b ha hb]
    calc
      _ = 3*(H8 a*(s*H8 b+t*H9 b) - H8 b*(s*H8 a+t*H9 a)) := by grind only
      _ = _ := by rw [hs, ht]; grind only
  have z := cancel _ _ hd e
  constructor
  · apply cancel _ _ hh
    rw [z] at hs
    grind only
  · exact z

end RKResearch.DIRK14.M4.Leakage
#print axioms RKResearch.DIRK14.M4.Leakage.h8Identity
#print axioms RKResearch.DIRK14.M4.Leakage.h9Identity
#print axioms RKResearch.DIRK14.M4.Leakage.bezout
#print axioms RKResearch.DIRK14.M4.Leakage.twoNodeDet
#print axioms RKResearch.DIRK14.M4.Leakage.twoLeakageCoeffsZero
