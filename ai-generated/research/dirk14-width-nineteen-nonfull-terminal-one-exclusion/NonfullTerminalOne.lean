module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.NonfullTerminalOne

open Lean.Grind
variable {K : Type} [CommRing K]

def d6 (x : K) : K :=
  1 - 27*x + 225*x^2 - 825*x^3 + 1485*x^4 - 1287*x^5 + 429*x^6

def legendre6 (x : K) : K :=
  1 - 42*x + 420*x^2 - 1680*x^3 + 3150*x^4 - 2772*x^5 + 924*x^6

def legendre7 (x : K) : K :=
  -1 + 56*x - 756*x^2 + 4200*x^3 - 11550*x^4 + 16632*x^5 - 12012*x^6 + 3432*x^7

theorem reflectD (x : K) : d6 (1-x) = d6 x := by
  simp only [d6]
  grind only

theorem shiftedLegendre (x : K) :
    legendre6 x = (2*x-1)*legendre7 x + 16*x*(1-x)*d6 x := by
  simp only [d6, legendre6, legendre7]
  grind only

theorem quarticDeterminantCore (t : K) :
    9*(8*t^2-9*t+2)*(2*t-1)*(10*t^2-10*t+1)
      -(70*t^3-112*t^2+51*t-6)*(20*t^2-20*t+3)
       = 4*t*(t-1)^2*(10*t^2-15*t+6) := by grind only

theorem positiveQuadratic (t : K) :
    8*(10*t^2-15*t+6) = 5*(4*t-3)^2+3 := by grind only

theorem projectedLeadingReads (a b g u h : K) :
    (a-g*h)+h*g = a ∧ (b-u*g*h)+h*(u*g) = b := by
  constructor <;> grind only

def mulLin (coeffs : List Int) (r : Int) : List Int :=
  List.zipWith (·+·) (coeffs.map (-r * ·) ++ [0]) (0::coeffs)

def nodal (sites : List Int) : List Int := sites.foldl mulLin [1]

def clearPrimitive (x : Int) (coeffs : List Int) : Int :=
  coeffs.zipIdx.foldl (fun acc (a,k) => acc + a*(420/Int.ofNat (k+2))*x^(k+2)) 0

def oneRootCuts (sites : List Int) : List Int :=
  sites.map fun u => clearPrimitive u (nodal (sites.filter (· != u)))

def twoRootCuts (sites : List Int) : List Int :=
  sites.flatMap fun u =>
    (sites.filter (· != u)).map fun v =>
      clearPrimitive u (nodal (sites.filter (fun x => x != u && x != v)))

def splitCheck (p : Int) (sites : List Int) : Bool :=
  ((nodal sites).map fun a => (429*a)%p) =
    ([1,-27,225,-825,1485,-1287,429].map fun a => a%p)

def productMod (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun y x => (y*x)%p) 1

theorem split131 :
    splitCheck 131 [4,12,27,105,120,128] = true ∧
    productMod 131 (oneRootCuts [4,12,27,105,120,128]) = 86 ∧
    productMod 131 (twoRootCuts [4,12,27,105,120,128]) = 127 := by decide

theorem split1237 :
    splitCheck 1237 [184,435,507,731,803,1054] = true ∧
    productMod 1237 (oneRootCuts [184,435,507,731,803,1054]) = 943 ∧
    productMod 1237 (twoRootCuts [184,435,507,731,803,1054]) = 400 := by decide

theorem slotBudget :
    19-8-6-1 = (4:Nat) ∧ (4:Nat) > 6-3 ∧
    19-2-8 = (9:Nat) ∧ 9+4=(13:Nat) ∧ 7-4=(3:Nat) := by decide

end RKResearch.DIRK14.NonfullTerminalOne

#print axioms RKResearch.DIRK14.NonfullTerminalOne.projectedLeadingReads
#print axioms RKResearch.DIRK14.NonfullTerminalOne.split131
#print axioms RKResearch.DIRK14.NonfullTerminalOne.split1237
