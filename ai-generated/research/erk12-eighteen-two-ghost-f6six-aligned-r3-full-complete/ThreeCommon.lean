module

public import Init

@[expose] public section
namespace RKResearch.ERK12AlignedFullR3

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def modP (x : Int) : Int := x % 181

def putPow : Nat → Nat → Int → Int → Int
  | 0, _, _, z => z
  | f+1, n, a, z =>
    if n == 0 then z
    else putPow f (n/2) (modP (a*a)) (if n%2==1 then modP (z*a) else z)

def powP (a : Int) (n : Nat) : Int := putPow 12 n (modP a) 1

def coeff (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0

def mulLin (p : List Int) (a : Int) : List Int :=
  (List.range (p.length+1)).map fun i =>
    modP ((if i==0 then 0 else coeff p (i-1))-a*coeff p i)

def roots : List Int := [52,81,91,101,130]

def D (x : Int) : Int := modP (-1+x*(20+x*(-120+x*(300+x*(-330+132*x)))))

def pairs (xs : List Int) : List (Int × Int) :=
  xs.zipIdx.flatMap fun (x,i) => (xs.drop (i+1)).map fun y => (x,y)

def parent (a : Int) : List Int := roots.filter (· != a)

def den (a : Int) : Int := (parent a).foldl (fun d y => modP (d*(a-y))) a

def column (a x : Int) : Int :=
  let polynomial := (parent a).foldl mulLin [1]
  let i := polynomial.zipIdx.foldl (fun s (v,j) =>
     modP (s+v*powP x (j+2)*powP (Int.ofNat (j+2)) 179)) 0
  modP (i*powP (den a) 179)

def minor (a b x y : Int) : Int :=
  modP (column a x * column b y - column b x * column a y)

def supportedTests : List Int :=
  (pairs roots).map fun (a,b) =>
    let other := roots.filter fun x => x != a && x != b
    let minors := (pairs other).map fun (x,y) => minor a b x y
    (minors.filter (· != 0)).headD 0

theorem splitGuards :
    roots.Nodup ∧ roots.map D=[0,0,0,0,0] ∧
    roots.all (fun x => x != 0 && x != 1 && den x != 0)=true ∧
    modP 132 ≠ 0 := by decide

theorem offTwoNodes :
    roots.all (fun a => roots.all (fun x => column a x != 0)) = true ∧
    supportedTests.length=10 ∧ supportedTests.all (· != 0)=true ∧
    supportedTests.foldl (fun a b => modP (a*b)) 1=46 := by decide

theorem quotientBudget :
    (12 : Nat)-2-1=9 ∧ (7 : Int)-5-3=-1 ∧
    (8 : Nat)-6-2=0 ∧ (2 : Nat)*6+3+1=16 := by decide

end RKResearch.ERK12AlignedFullR3

#print axioms RKResearch.ERK12AlignedFullR3.splitGuards
#print axioms RKResearch.ERK12AlignedFullR3.offTwoNodes
#print axioms RKResearch.ERK12AlignedFullR3.quotientBudget
