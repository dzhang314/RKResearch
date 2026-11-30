module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.EarlyRationalAccessory

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | h::t, k::u => (h+k)::addP t u

def mulP : List Int → List Int → List Int
  | [], _ => []
  | h::t, b => addP (b.map (h*·)) (0::mulP t b)

def modP (p : Int) (f : List Int) : List Int :=
  ((f.map (· % p)).reverse.dropWhile (· == 0)).reverse

def eval (f : List Int) (z : Int) : Int :=
  f.foldr (fun a w => a+z*w) 0

def lRoots : List Int := [37,47,51,143,147,157]
def jRoots : List Int := [412,790,1234,1300,1419]
def legendre6 : List Int := [1,-42,420,-1680,3150,-2772,924]
def jacobi5 : List Int := [-6,105,-560,1260,-1260,462]

def omittedFactor (roots : List Int) (x y : Int) : List Int :=
  (roots.filter (fun z => z != x && z != y)).foldl
    (fun a z => mulP a [-z,1]) [1]

def scaledPrimitive (f : List Int) (x : Int) : Int :=
  (f.zipIdx.map (fun (a,i) => a*(60/(i+2):Nat)*x^(i+2))).foldl (·+·) 0

def primGates (p inv60 : Int) (roots : List Int) : List Int :=
  roots.flatMap fun x =>
    (roots.filter (· != x)).map fun y =>
      (inv60 * scaledPrimitive (omittedFactor roots x y) x) % p

def prodMod (p : Int) (q : List Int) : Int :=
  q.foldl (fun a b => (a*b)%p) 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem fixedOrientations :
    lRoots.Nodup ∧ jRoots.Nodup ∧
    lRoots.all (fun z => z != 0 && eval legendre6 z % 193 == 0) = true ∧
    jRoots.all (fun z => z != 0 && eval jacobi5 z % 2267 == 0) = true ∧
    (924 : Int)%193 != 0 ∧ (462 : Int)%2267 != 0 ∧
    (60*74 : Int)%193 = 1 ∧ (60*1398 : Int)%2267 = 1 ∧
    (primGates 193 74 lRoots).length=30 ∧
    prodMod 193 (primGates 193 74 lRoots)=172 ∧
    (primGates 2267 1398 jRoots).length=20 ∧
    prodMod 2267 (primGates 2267 1398 jRoots)=809 := by decide

def contact40 : List Int :=
  [6,4,11,5,11,8,5,6,0,9,7,6,3,10,6,6,11,2,12,9,9,4,11,3,5,3,4,6,8,1,9,8,9,4,6,7,1,10,1,10,5]
def contact55 : List Int :=
  [3,8,12,2,4,8,7,0,10,11,9,7,11,10,5,11,9,12,11,4,0,3,5,2,3,8,8,2,0,7,10,11,8,11,4,11,8,8,11,2,1,12,6,6,7,9,11,5,7,2,8,5,6,3,12,6]
def bezoutA : List Int :=
  [11,5,5,2,5,6,9,11,11,3,7,6,3,1,11,1,8,9,12,9,6,0,5,3,7,8,3,0,9,3,7,6,6,4,9,6,12,3,9,3,3,4,7,7,2,4,6,1,5,6,2,6,11,6,3]
def bezoutB : List Int :=
  [0,10,3,0,10,6,2,8,11,2,3,8,4,11,10,1,4,1,3,1,3,1,8,1,6,4,1,5,11,3,2,10,11,2,10,5,12,10,8,4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem contactBezout :
    contact40.length=41 ∧ contact40.getLast? = some 5 ∧
    contact55.length=56 ∧ contact55.getLast? = some 6 ∧
    modP 13 (addP (mulP contact40 bezoutA) (mulP contact55 bezoutB)) = [1] := by decide

theorem gradeBudget :
    4+4=8 ∧ 8+3=11 ∧ 7+4=11 ∧ 3+4+4=11 ∧
    4+1+1=6 ∧ 4+2+1=7 ∧ 4+7=11 ∧
    13+3+1+2=19 ∧ 13+3+3=19 := by decide

end RKCert.Research.ERK12.EarlyRationalAccessory
