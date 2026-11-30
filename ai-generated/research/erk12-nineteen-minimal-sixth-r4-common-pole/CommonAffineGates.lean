module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.CommonAffineGates

def eval (f : List Int) (x : Int) : Int :=
  f.foldr (fun a y => a + x*y) 0

def productMod (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun x y => (x*y) % p) 1

def distinctPairs (xs : List Int) : List (Int × Int) :=
  xs.flatMap fun u => (xs.filter (· != u)).map fun x => (u,x)

def pick2 : List Int → List (Int × Int)
  | [] => []
  | u::us => us.map (u, ·) ++ pick2 us

def fixedLinearRoots : List Int := [412,790,1234,1300,1419]
def fixedUnitRoots : List Int := [2,9,22,35,42]
def jacobi5 : List Int := [-6,105,-560,1260,-1260,462]
def unitQuotient : List Int := [-13,260,-1560,3900,-4290,1716]

theorem fixedLinear :
    fixedLinearRoots.Nodup ∧
    (fixedLinearRoots.all fun x => x != 0 && eval jacobi5 x % 2267 == 0) = true ∧
    462 % (2267 : Int) != 0 ∧
    (distinctPairs fixedLinearRoots).length = 20 ∧
    productMod 2267 ((distinctPairs fixedLinearRoots).map fun (u,x) =>
      10*u^2-12*u*x+3*x^2) = 142 := by decide

def lowerMomentMod43 (u v x : Int) (j : Nat) : Int :=
  let inv (n : Nat) : Int := (Int.ofNat n ^ 41) % 43
  (x^(j+3)*inv (j+3) - (u+v)*x^(j+2)*inv (j+2) +
    u*v*x^(j+1)*inv (j+1)) % 43

def unitDeterminants : List Int :=
  fixedUnitRoots.flatMap fun x =>
    (pick2 (fixedUnitRoots.filter (· != x))).map fun (u,v) =>
      lowerMomentMod43 u v x 1 * lowerMomentMod43 u v x 3 -
        lowerMomentMod43 u v x 2 ^ 2

theorem fixedUnit :
    fixedUnitRoots.Nodup ∧
    (fixedUnitRoots.all fun x =>
      x != 0 && x != 1 && eval unitQuotient x % 43 == 0) = true ∧
    eval unitQuotient 1 = 13 ∧ 1716 % (43 : Int) != 0 ∧
    unitDeterminants.length = 30 ∧ productMod 43 unitDeterminants = 20 := by decide

def reachable (ds : List Nat) (n : Nat) : Bool :=
  ds.foldl (fun ns d => ns ++ ns.map (·+d)) [0] |>.contains n

def degreeProfiles : List (List Nat) :=
  [[1,1,1,1,1,1,1,73], [2,2,2,5,6,63], [7,7,9,11,21,25], [1,24,55]]

theorem commonDegreeSet :
    (List.range 81).filter
      (fun n => degreeProfiles.all fun ds => reachable ds n) = [0,80] := by decide

def permAdd (a b : List Int) : List Int :=
  match a,b with
  | [],b => b
  | a,[] => a
  | x::xs,y::ys => (x+y)::permAdd xs ys

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x::xs, y => permAdd (y.map (x*·)) (0::polyMul xs y)

def modPoly (p : Int) (f : List Int) : List Int :=
  ((f.map (· % p)).reverse.dropWhile (· == 0)).reverse

def e0tail : List Int := [1,10,11,15,14,4,17,2]
def e1tail : List Int := [19,16,22,16,9,8,5,11]

theorem lowerGcdA :
    modPoly 29 (permAdd
      (polyMul [8,12,26,10,15,11] e0tail)
      (polyMul [21,8,7,16,26,27] e1tail)) = [1] := by decide

def sylvesterLowerColumns : Array (Array Int) :=
  ([e0tail,e1tail].flatMap fun f =>
    (List.range 8).map fun j =>
      (List.replicate (j+1) 0 ++ f ++ List.replicate (7-j) 0).toArray).toArray

def lowerMinor : List (List Int) :=
  (List.range 15).map fun i =>
    (List.range 15).map fun j => sylvesterLowerColumns[j+1]![i+1]!

def detModRows (p : Int) (fuel : Nat) (rows : List (List Int)) : Int :=
  match fuel, rows with
  | _, [] => 1
  | 0, _ => 0
  | n+1, rows =>
    match rows.span (fun r => (r.headD 0) % p == 0) with
    | (_, []) => 0
    | (zeros, pivot::tail) =>
      let d := pivot.headD 0 % p
      let inv := (d ^ (p.toNat-2)) % p
      let reduce (r : List Int) : List Int :=
        let factor := (r.headD 0 * inv) % p
        List.zipWith (fun x y => (x-factor*y)%p) r.tail pivot.tail
      let sign := if zeros.length % 2 == 0 then 1 else -1
      (sign * d * detModRows p n ((zeros++tail).map reduce)) % p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem lowerUnitMinor : detModRows 29 15 lowerMinor = 20 := by decide

def h29 : List Int := [12,18,1]
def t29 : List Int := [24,5,13,3,1,11]
def q29 : List Int := [2,24,6,11]
def v29 : List Int := [9,24,22,7]

theorem upperGate :
    modPoly 29 (polyMul h29 q29) = t29 ∧
    modPoly 29 (permAdd (polyMul [18,6,3] q29)
      (polyMul [9,4,16] v29)) = [1] ∧
    (22 : Int)*4 % 29 = 1 ∧
    (3 : Int)*10 % 29 = 1 := by decide

theorem trueGateBudget :
    1+3+7 = 11 ∧ 4+3+4 = 11 ∧ 3+8 = 11 ∧
    3+7 = 10 ∧ 4+7 = 11 ∧ 5+4+2 = 11 ∧ 6+5 = 11 := by decide

end RKCert.Research.ERK12.CommonAffineGates
