module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantDormantFifth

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

def coeff (f : List Int) (j : Nat) : Int := f[j]?.getD 0

def convolve (p : Int) (f g : List Int) : List Int :=
  (List.range (f.length+g.length-1)).map fun j =>
    ((List.range (j+1)).foldl (fun s i => s+coeff f i*coeff g (j-i)) 0) % p


def trim (f : List Int) : List Int := (f.reverse.dropWhile (· == 0)).reverse

def polyAdd (p : Int) (f g : List Int) : List Int :=
  trim ((List.range (max f.length g.length)).map fun i => (coeff f i+coeff g i) % p)

def scale (p : Int) (f : List Int) (c : Int) : List Int := trim (f.map (fun x => c*x % p))

def sub (p : Int) (f g : List Int) : List Int := polyAdd p f (scale p g (-1))

def polyMul (p : Int) (f g : List Int) : List Int := trim (convolve p f g)

def monicReduce (p : Int) (f g : List (List Int)) : List (List Int) :=
  let n := g.length-1
  let positions := List.range n
  f.foldr (fun c out =>
    let top := (out[n-1]?).getD []
    positions.map (fun j =>
      let swapped := if j=0 then c else (out[j-1]?).getD []
      sub p swapped (polyMul p top ((g[j]?).getD [])))) (positions.map (fun _ => []))

def remFuel (p : Int) (g : List Int) (ig : Int) : Nat → List Int → List Int
  | 0, f => f
  | n+1, f =>
    if f.isEmpty || f.length < g.length then f else
      let r := ig * f.getLastD 0 % p
      remFuel p g ig n (sub p f (List.replicate (f.length-g.length) 0 ++ scale p g r))

def gcdFuel (p : Int) : Nat → List Int → List Int → List Int
  | 0, _, _ => []
  | n+1, f, g =>
    if g.isEmpty then f else
      gcdFuel p n g (remFuel p g (inv p (g.getLastD 0)) (f.length+1) f)

def qc (p r : Int) (q₀ q₁ q₂ : List Int) : List Int :=
  polyAdd p (polyAdd p q₀ (scale p q₁ r)) (polyAdd p (scale p q₂ (r*r)) [r*r*r % p])

def formulas (p a b : Int) : List (List Int) :=
  let P := (quotient (quotient D a) b).map (fun c => [c % p])
  let q₀ := [0,0,0,-4*inv p 35 % p]
  let q₁ := [0,0,6*inv p 7 % p]
  let q₂ := [0,-12*inv p 7 % p]
  let Ft := [[0,0,-3 % p],[0,12],[-10 % p]]
  let R := monicReduce p P [q₀,q₁,q₂,[1]]
  let r₀ := R[0]?.getD []
  let r₁ := R[1]?.getD []
  let r₂ := R[2]?.getD []
  let f₀₁ := sub p (polyMul p r₀ [0,12]) (polyMul p r₁ [0,0,-3 % p])
  let f₀₂ := sub p (polyMul p r₀ [-10 % p]) (polyMul p r₂ [0,0,-3 % p])
  let ex := fun x =>
    let ell := [polyAdd p q₁ (polyAdd p (scale p q₂ x) [x*x % p]),
                polyAdd p q₂ [x % p],[1]]
    let pr := monicReduce p P ell
    let fr := monicReduce p Ft ell
    sub p (polyMul p (pr[0]?.getD []) (fr[1]?.getD []))
          (polyMul p (pr[1]?.getD []) (fr[0]?.getD []))
  [f₀₁,f₀₂,ex a,ex b,qc p a q₀ q₁ q₂,qc p b q₀ q₁ q₂]

def checkedPair (p a b : Int) : Bool :=
  let f := formulas p a b
  let read := fun j => (f[j]?).getD []
  f.map List.length == [6,5,6,6,4,4] &&
  ([(0,1),(4,2),(5,3),(4,5)].all (fun (i,j) =>
    (gcdFuel p 8 (read i) (read j)).length == 1))

def allPairs (p : Int) (rs : List Int) : Bool :=
  rs.length==6 &&
  rs.eraseDups.length==6 &&
  rs.all (fun r => r>0 && r<p && r != 1 && horner D r % p==0) &&
  rs.all (fun a => (rs.filter (· != a)).all (checkedPair p a))

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fixedGuards1237 : allPairs 1237 [184,435,507,731,803,1054]=true := by decide
theorem fixedGuards202751 : allPairs 202751 [8122,39185,86172,116580,163567,194630]=true := by decide
theorem fixedGuards202987 : allPairs 202987 [9318,19286,22445,180543,183702,193670]=true := by decide

end RKResearch.DIRK14.M5InvariantDormantFifth

#print axioms RKResearch.DIRK14.M5InvariantDormantFifth.fixedGuards1237
#print axioms RKResearch.DIRK14.M5InvariantDormantFifth.fixedGuards202751
#print axioms RKResearch.DIRK14.M5InvariantDormantFifth.fixedGuards202987
