module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantCubicOverlap

open Lean.Grind

def D : List Int := [1,-27,225,-825,1485,-1287,429]

def horner (f : List Int) (x : Int) : Int :=
  f.foldr (fun c r => c+x*r) 0

def quotient (f : List Int) (a : Int) : List Int :=
  f.reverse.dropLast.foldl (fun out c => (c+a*out.headD 0)::out) []

def powStep (p : Int) : Nat → Int → Nat → Int
  | 0, _, _ => 1
  | n+1, a, e =>
    if e = 0 then 1 else
    ((if e % 2 = 1 then a else 1) * powStep p n (a*a % p) (e/2)) % p

def pow (p a : Int) (e : Nat) : Int := powStep p 20 (a % p) e

def inv (p x : Int) : Int := pow p x (p-2).toNat

def rootCheck (p : Int) (roots : List Int) : Bool :=
  roots.length == 6 &&
  (roots.filter (fun x => x != 0 && x != 1)).length == 6 &&
  (roots.all (fun x => 0 ≤ x && x < p && horner D x % p == 0)) &&
  roots.eraseDups.length == 6

def r₁ : List Int := [184,435,507,731,803,1054]
def r₂ : List Int := [228,425,610,752,937,1134]
def r₃ : List Int := [8122,39185,86172,116580,163567,194630]
def r₄ : List Int := [9318,19286,22445,180543,183702,193670]


variable {R : Type} [CommRing R]

theorem halfClockIntegral (u a : R) :
    3*a^4-4*(u+a)*a^3+6*u*a^3 = a^3*(2*u-a) := by
  grind only

theorem thirdVisibleIntegral (b : R) :
    12-15*(3+b)+20*(2+3*b)-60*b = 7-15*b := by
  grind only

theorem threeNodePrimitiveRemainder (a b c x : R) :
    12*x^4-15*a*x^3+20*b*x^2-30*c*x
      = (12*x-3*a)*(x^3-a*x^2+b*x-c)
        +(-3*a^2+8*b)*x^2+(3*a*b-18*c)*x-3*a*c := by
  grind only

theorem sameClockDifference (a b u v p q : R)
    (ha : a=p+u*q) (hb : b=p+v*q) :
    a-b=(u-v)*q := by
  grind only

theorem twoSilentRootIdentity (τ a b : R) (h0 : a=0) (hτ : a+b*τ=0) :
    b*τ=0 := by
  grind only

def modProd (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun a b => a*b%p) 1

def contacts (p a b : Int) : List Int :=
  let R := quotient (quotient D a) b
  let x := 2*a
  let y := 7*inv p 15*a % p
  [horner D x % p, horner D y % p,
    (87808*inv p 3796875*horner R x+32*inv p 225*horner R y) % p]

def shape (p a t : Int) : Int :=
  let z := 2*a
  (35*z*z*z-60*z*z*t+30*z*t*t-4*t*t*t) % p

def checked (p : Int) (rs : List Int) : List Int :=
  (rs.flatMap (fun a => (rs.filter (· != a)).map (contacts p a))).foldl
    (fun out l => List.zipWith (fun x y => x*y%p) out l) [1,1,1]
  ++ [modProd p (rs.flatMap (fun a => rs.map (shape p a)))]

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem shortFixedProducts :
    rootCheck 1237 r₁=true ∧ rootCheck 1361 r₂=true ∧
    rootCheck 202751 r₃=true ∧ rootCheck 202987 r₄=true ∧
    checked 1237 r₁ = [233,615,960,1109] ∧
    checked 1361 r₂ = [105,879,610,1098] ∧
    checked 202751 r₃ = [180564,130113,14738,77399] ∧
    checked 202987 r₄ = [83393,123368,173872,198121] := by decide

end RKResearch.DIRK14.M5InvariantCubicOverlap

#print axioms RKResearch.DIRK14.M5InvariantCubicOverlap.halfClockIntegral
#print axioms RKResearch.DIRK14.M5InvariantCubicOverlap.thirdVisibleIntegral
#print axioms RKResearch.DIRK14.M5InvariantCubicOverlap.threeNodePrimitiveRemainder
#print axioms RKResearch.DIRK14.M5InvariantCubicOverlap.shortFixedProducts
