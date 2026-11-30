module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantCubicRepeat

open Lean.Grind

variable {R : Type} [CommRing R]

theorem centeredRead (p B W WP L : R) (mass : p*B-W=p*L) (head : p*W-WP=0) :
    p*B-W=p*L ∧ p*W-WP=0 := ⟨mass,head⟩

theorem quadraticRemainderContact (a b z₁ z₂ u : R)
    (h₁ : a+b*z₁=u*z₁) (h₂ : a+b*z₂=u*z₂) :
    a*(z₂-z₁)=0 := by
  grind only

theorem anchoredHeadSupport (c a b v p : R)
    (h : c=0 ∨ c=a ∨ c=b ∨ v=0) :
    c*(c-a)*(c-b)*(p*v)=0 := by
  grind only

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

def coeff (f : List Int) (j : Nat) : Int := f[j]?.getD 0

def convolve (p : Int) (f g : List Int) : List Int :=
  (List.range (f.length+g.length-1)).map fun j =>
    ((List.range (j+1)).foldl (fun s i => s+coeff f i*coeff g (j-i)) 0) % p

def rem2 (p : Int) (f : List Int) (l₀ l₁ : Int) : Int × Int :=
  f.foldr (fun c (r₀,r₁) => ((c-r₁*l₀) % p,(r₀-r₁*l₁) % p)) (0,0)

def checks (p t a : Int) : List Int :=
  let ns := inv p 429
  let Pt := (quotient (quotient D t) a).zipIdx.map (fun (c,j) => c*ns*pow p t j % p)
  let regular := Pt.zipIdx.foldl (fun s (c,j) =>
      (s-c*inv p (((j:Int)+2)*((j:Int)+3))) % p) 0
  let A := [-inv p 14,9*inv p 14,-3*inv p 2,1]
  let B := [inv p 5,-1,1]
  let z := a*inv p t % p
  let pivot := horner B z % p
  let u := -horner A z*inv p pivot % p
  let Q := A.zipIdx.map (fun (c,j) => (c+u*coeff B j) % p)
  let L := quotient Q z
  let V := convolve p Q [-1,1]
  let C := (List.range 4).map (fun j =>
     ((List.range (4-j)).foldl (fun s d => s+coeff V (j+d+1)*inv p ((d:Int)+2)) 0) % p)
  let (rr,_) := rem2 p (convolve p Pt C) (coeff L 0) (coeff L 1)
  [regular,pivot,rr]

def allChecks (p : Int) (roots : List Int) : List Int :=
  (roots.flatMap (fun t => (roots.filter (· != t)).map (checks p t))).foldl
    (fun out l => List.zipWith (fun x y => x*y % p) out l) [1,1,1]

def rootCheck (p : Int) (roots : List Int) : Bool :=
  roots.length == 6 &&
  (roots.filter (fun x => x != 0 && x != 1)).length == 6 &&
  (roots.all (fun x => 0 ≤ x && x < p && horner D x % p == 0)) &&
  roots.eraseDups.length == 6

def r₁ : List Int := [184,435,507,731,803,1054]
def r₂ : List Int := [228,425,610,752,937,1134]
def r₃ : List Int := [8122,39185,86172,116580,163567,194630]
def r₄ : List Int := [9318,19286,22445,180543,183702,193670]

theorem fourSplitRoots :
    rootCheck 1237 r₁ = true ∧ rootCheck 1361 r₂ = true ∧
    rootCheck 202751 r₃ = true ∧ rootCheck 202987 r₄ = true := by
  decide

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fullProducts :
    allChecks 1237 r₁ = [1003,1162,1129] ∧
    allChecks 1361 r₂ = [132,850,936] ∧
    allChecks 202751 r₃ = [157414,33017,198546] ∧
    allChecks 202987 r₄ = [8689,47484,63013] := by
  decide

end RKResearch.DIRK14.M5InvariantCubicRepeat

#print axioms RKResearch.DIRK14.M5InvariantCubicRepeat.quadraticRemainderContact
#print axioms RKResearch.DIRK14.M5InvariantCubicRepeat.anchoredHeadSupport
#print axioms RKResearch.DIRK14.M5InvariantCubicRepeat.fourSplitRoots
#print axioms RKResearch.DIRK14.M5InvariantCubicRepeat.fullProducts
