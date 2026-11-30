module

import Init

namespace RKResearch.ERK12SoleGhostColumnSquare

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def m (x : Int) : Int := x % 113
def mul (a b : Int) : Int := m (a*b)
def inv (x : Int) : Int :=
  let a := m x
  let a2 := mul a a
  let a4 := mul a2 a2
  let a8 := mul a4 a4
  let a16 := mul a8 a8
  let a32 := mul a16 a16
  let a64 := mul a32 a32
  mul (mul (mul (mul (mul a64 a32) a8) a4) a2) a

def roots : List Int := [7,21,57,93,107]
def D (x : Int) : Int := -1+x*(20+x*(-120+x*(300+x*(-330+x*132))))

theorem splitGuard :
    roots.Nodup ∧ (roots.all (fun a => a != 0 && a != 1) = true) ∧
    (roots.map (fun a => m (D a)) = [0,0,0,0,0]) ∧ m 132 ≠ 0 := by decide

def pairs : List Int → List (List Int)
  | [] => []
  | a::as => (as.map (fun b => [a,b])) ++ pairs as

def triples : List Int → List (List Int)
  | [] => []
  | a::as => ((pairs as).map (fun bs => a::bs)) ++ triples as

def mulLinear (a : Int) (f : List Int) : List Int :=
  (0::f).zipWith (fun i j => m (i-a*j)) (f++[0])

def integ (f : List Int) (u : Int) : Int :=
  f.zipIdx.foldl (fun acc (a,j) =>
    let k := j+2
    m (acc + a*m (u^k)*inv (Int.ofNat k))) 0

def inventory (shapes : List (List Int)) : Nat × Int :=
  shapes.foldl (fun acc s =>
    let f := s.foldl (fun g a => mulLinear a g) [1]
    let omitted := ((roots ++ [1]).filter (fun a => !s.contains a))
    s.foldl (fun acc a =>
      let r := mulLinear a f
      omitted.foldl (fun (n,z) u => (n+1,mul z (integ r u))) acc) acc) (0,1)

theorem repeatedQuadratic : inventory (pairs roots) = (80,94) := by decide
theorem repeatedCubic : inventory (triples roots) = (90,101) := by decide

end RKResearch.ERK12SoleGhostColumnSquare

#print axioms RKResearch.ERK12SoleGhostColumnSquare.splitGuard
#print axioms RKResearch.ERK12SoleGhostColumnSquare.repeatedQuadratic
#print axioms RKResearch.ERK12SoleGhostColumnSquare.repeatedCubic
