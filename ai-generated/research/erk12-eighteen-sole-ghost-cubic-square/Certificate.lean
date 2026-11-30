module

public import Init

@[expose] public section

namespace RKResearch.ERK12SoleGhostCubicSquare

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

def roots181 : List Int := [52,81,91,101,130]
def roots283 : List Int := [69,106,142,178,215]
def D (x : Int) : Int := -1+x*(20+x*(-120+x*(300+x*(-330+x*132))))

def guard (p : Int) (r : List Int) : Bool :=
  r.all (fun x => x != 0 && x != 1 && D x % p == 0) &&
    (132 % p != 0) && (r.eraseDups.length == 5)

theorem splitGuard : guard 181 roots181 && guard 283 roots283 = true := by decide

def inv (p x : Int) : Int :=
  let a := x % p
  let a2 := a*a % p
  let a4 := a2*a2 % p
  let a8 := a4*a4 % p
  let a16 := a8*a8 % p
  let a32 := a16*a16 % p
  let a64 := a32*a32 % p
  let a128 := a64*a64 % p
  if p = 181 then (a128*a32*a16*a2*a) % p
  else let a256 := a128*a128 % p; (a256*a16*a8*a) % p

def mulLinear (z : Int) (f : List Int) : List Int :=
  (0::f).zipWith (fun a b => a-z*b) (f++[0])

def M (p : Int) (r : List Int) (v : Int) (j : Nat) : Int :=
  let f := r.foldl (fun f z => mulLinear z f) [1]
  f.zipIdx.foldl (fun acc (a,k) =>
    let n := k+j+2; (acc+a*(v^n % p)*inv p (Int.ofNat n)) % p) 0

def pairs : List Int → List (List Int)
  | [] => []
  | a::rs => (rs.map (fun b => [a,b])) ++ pairs rs

def triples : List Int → List (List Int)
  | [] => []
  | a::rs => ((pairs rs).map (fun ab => a::ab)) ++ triples rs

def product (p : Int) (r : List Int) : Int :=
  r.foldl (fun a b => (a*b) % p) 1

def singleRows (p : Int) (r : List Int) (d : Nat) (s : List Int) : List (Int × Int) :=
  ((r.filter (fun x => !s.contains x)) ++ [1]).map fun u =>
    let a := M p s u 0
    let b := M p s u 1
    let gate := if d = 2 then (a*M p s u 2-b*b) % p else
      M p s ((b*inv p a) % p) 0
    (a,gate)

def buildRows (p : Int) (r : List Int) (d : Nat) : List (List Int) → List (Int × Int)
  | [] => []
  | s::ss => singleRows p r d s ++ buildRows p r d ss

def inventory (p : Int) (r : List Int) (d : Nat) : Nat × Int × Int :=
  let shapes := if d = 2 then pairs r else triples r
  let rows := buildRows p r d shapes
  (rows.length,product p (rows.map Prod.fst),product p (rows.map Prod.snd))

theorem quadTable : inventory 181 roots181 2 = (40,81,52) := by decide
theorem cubicTable : inventory 283 roots283 3 = (30,227,133) := by decide

end RKResearch.ERK12SoleGhostCubicSquare

#print axioms RKResearch.ERK12SoleGhostCubicSquare.splitGuard
#print axioms RKResearch.ERK12SoleGhostCubicSquare.quadTable
#print axioms RKResearch.ERK12SoleGhostCubicSquare.cubicTable
