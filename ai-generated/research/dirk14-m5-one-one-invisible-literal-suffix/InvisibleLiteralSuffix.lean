module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.InvisibleLiteralSuffix

def D : List Int := [1,-27,225,-825,1485,-1287,429]
def eval (p : List Int) (a : Int) : Int := p.foldr (fun c v => c+a*v) 0
def guards (R : List Int) : List Int :=
  R.flatMap fun a => (R.filter (· != a)).map fun b => 2*b-a
def prodMod (p : Int) (R : List Int) : Int :=
  R.foldl (fun a b => a*b%p) 1
def p1237 : List Int := [184,435,507,731,803,1054]
def p202751 : List Int := [8122,39185,86172,116580,163567,194630]

theorem fixed1237 :
    p1237.all (fun a => eval D a % 1237 == 0) = true ∧
    (guards p1237).length=30 ∧ prodMod 1237 (guards p1237)=1053 := by decide

theorem fixed202751 :
    p202751.all (fun a => eval D a % 202751 == 0) = true ∧
    (guards p202751).length=30 ∧ prodMod 202751 (guards p202751)=142408 := by decide

open Lean.Grind
variable {K : Type} [CommRing K]

theorem thirdPrefixPrimitive (a b : K) :
    3*a^4-4*(a+b)*a^3+6*a*b*a^2 = a^3*(2*b-a) := by grind only

theorem clearedTap (a u : K) :
    (a*(2*a-3*u))*a+a^3=3*(a-u)*a^2 ∧
    (a*(2*a-3*u))*a^2+a^3*u=2*(a-u)*a^3 := by
  constructor <;> grind only

theorem grades : (4+6:Nat)=10 ∧ (4+5:Nat)=9 ∧ (3+3+1:Nat)=7 := by decide

end RKResearch.DIRK14.InvisibleLiteralSuffix

#print axioms RKResearch.DIRK14.InvisibleLiteralSuffix.fixed1237
#print axioms RKResearch.DIRK14.InvisibleLiteralSuffix.fixed202751
#print axioms RKResearch.DIRK14.InvisibleLiteralSuffix.clearedTap
