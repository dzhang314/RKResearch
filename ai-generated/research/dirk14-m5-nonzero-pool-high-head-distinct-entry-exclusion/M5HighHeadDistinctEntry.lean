module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDistinctEntry

open Lean.Grind

variable {R : Type} [CommRing R]

theorem mixedContrastRead (p μ ν oneC oneH vC vH : R)
    (hC : oneC=1) (hH : oneH=1) (hzero : vC=0) (hmodel : vH=p) :
    μ*(p*oneC-vC)+ν*(p*oneH-vH)=μ*p := by
  grind only

theorem twoAnchorsKillMixedEntry (r τ z : R) (h : r=0 ∨ r=τ ∨ z=0) :
    r*(r-τ)*z=0 := by
  grind only

theorem firstPivotCommutator (r d z : R) :
    r*(d*z)-d*(r*z)-d*(d*z)=-(d*d*z) := by
  grind only

def slopePolynomial : List Int := [1,-27,225,-825,1485,-1287,429]
def anchoredPolynomial : List Int := 0 :: slopePolynomial
def leakagePolynomial : List Int := [0,14,-336,2520,-8400,13860,-11088,3432]

def horner (f : List Int) (x : Int) : Int :=
  f.foldr (fun c out => c+x*out) 0

def quotient (f : List Int) (a : Int) : List Int :=
  f.reverse.dropLast.foldl (fun out c => (c+a*out.headD 0)::out) []

def primitive420 (f : List Int) (a : Int) : Int :=
  a*horner (f.zipIdx.map (fun (c,j) => c*(420/((j:Int)+1)))) a

def modularProduct (p : Int) (l : List Int) : Int :=
  l.foldl (fun out x => out*x % p) 1

def checks (p inv420 : Int) (roots : List Int) : List Int :=
  let pairs := roots.flatMap (fun a => (roots.filter (· != a)).map (a, ·))
  let one := pairs.map (fun (a,_) => (primitive420 (quotient anchoredPolynomial a) a % p)*inv420 % p)
  let two := pairs.map (fun (a,t) =>
      (primitive420 (quotient (quotient anchoredPolynomial a) t) a % p)*inv420 % p)
  let h8 := roots.map (fun a => horner leakagePolynomial a % p)
  [modularProduct p one, modularProduct p two, modularProduct p h8]

def rootCheck (p : Int) (roots : List Int) : Bool :=
  roots.length == 6 &&
  (roots.filter (fun a => a != 0 && a != 1)).length == 6 &&
  (roots.all (fun a => 0 ≤ a && a < p && horner slopePolynomial a % p == 0)) &&
  roots.eraseDups.length == 6

theorem fourSplitRootLists :
    rootCheck 1237 [184,435,507,731,803,1054] = true ∧
    rootCheck 1361 [228,425,610,752,937,1134] = true ∧
    rootCheck 202751 [8122,39185,86172,116580,163567,194630] = true ∧
    rootCheck 202987 [9318,19286,22445,180543,183702,193670] = true := by
  decide

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fourPrimeProducts :
    checks 1237 1022 [184,435,507,731,803,1054]=[209,366,1205] ∧
    checks 1361 256 [228,425,610,752,937,1134]=[1045,295,1192] ∧
    checks 202751 139512 [8122,39185,86172,116580,163567,194630]=[28437,155223,69227] ∧
    checks 202987 182205 [9318,19286,22445,180543,183702,193670]=[137018,56164,195793] := by
  decide

end RKResearch.DIRK14.M5HighHeadDistinctEntry

#print axioms RKResearch.DIRK14.M5HighHeadDistinctEntry.mixedContrastRead
#print axioms RKResearch.DIRK14.M5HighHeadDistinctEntry.firstPivotCommutator
#print axioms RKResearch.DIRK14.M5HighHeadDistinctEntry.fourPrimeProducts
#print axioms RKResearch.DIRK14.M5HighHeadDistinctEntry.fourSplitRootLists
