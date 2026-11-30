module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.FixedPoleWindow

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::addP as bs

def mulP : List Int → List Int → List Int
  | [], _ => []
  | a::as, b => addP (b.map (a*·)) (0::mulP as b)

def eval (f : List Int) (x : Int) : Int :=
  f.foldr (fun a w => a+x*w) 0

def leg : List Int := [1,-42,420,-1680,3150,-2772,924]
def jac : List Int := [-6,105,-560,1260,-1260,462]
def upperL : List Int := [53,121,136,248,263,331]
def upperJ : List Int := [412,790,1234,1300,1419]
def ratioL : List (Int×Int) := [(37,134),(47,172),(51,27),(143,53),(147,115),(157,120)]
def ratioJ : List (Int×Int) := [(196,1405),(419,716),(1015,442),(1163,255),(1406,195)]

def valid (p : Int) (f roots : List Int) : Bool :=
  roots.all (fun x => x != 0 && x != 1 && eval f x % p == 0)

def scaledUpper (f : List Int) (x : Int) : Int :=
  (f.zipIdx.map (fun (a,i) => a*(60/(i+1):Nat)*(1-x^(i+1)))).foldl (·+·) 0

def upper (p inv : Int) (roots : List Int) : List Int :=
  roots.flatMap (fun x => (roots.filter (· != x)).map (fun y =>
    let f := (roots.filter (fun z => z != x && z != y)).foldl
      (fun a z => mulP a [-z,1]) [1]
    (inv*scaledUpper f x)%p))

def prodP (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun a b => (a*b)%p) 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem splitUpper :
    upperL.Nodup ∧ upperJ.Nodup ∧ valid 383 leg upperL = true ∧
    valid 2267 jac upperJ = true ∧ (924 : Int)%383 != 0 ∧
    (462 : Int)%2267 != 0 ∧ (60*83 : Int)%383=1 ∧
    (60*1398 : Int)%2267=1 ∧ (upper 383 83 upperL).length=30 ∧
    (upper 2267 1398 upperJ).length=20 ∧
    prodP 383 (upper 383 83 upperL)=60 ∧
    prodP 2267 (upper 2267 1398 upperJ)=1583 := by decide

def guards (r : Int) : List Int :=
  let d := 12*r*r*(30*r^3-50*r*r+35*r-9)
  let n := 50*r^3-78*r*r+33*r-3
  let e := (2*r-1)*(3*r-1)*(10*r*r-8*r+1)
  let k := 300*r^5-1060*r^4+1260*r^3-660*r*r+147*r-9
  let u := -2*r*(2*r-1)*(5*r-3)*(10*r*r-3)
  [d,n,e,k,u,u-k,u-r*k]

def ratios (p : Int) (rs : List (Int×Int)) : List Int :=
  rs.flatMap (fun (x,inv) => (rs.filter (fun y => y.1 != x)).map
    (fun y => ((1-y.1)*inv)%p))

def allGuards (p : Int) (rs : List (Int×Int)) : List Int :=
  (List.range 7).map (fun j =>
    prodP p ((ratios p rs).map (fun r => (guards r)[j]! % p)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem splitRatios :
    (ratioL.map Prod.fst).Nodup ∧ (ratioJ.map Prod.fst).Nodup ∧
    valid 193 leg (ratioL.map Prod.fst)=true ∧
    valid 1489 jac (ratioJ.map Prod.fst)=true ∧
    (924 : Int)%193 != 0 ∧ (462 : Int)%1489 != 0 ∧
    ratioL.all (fun (x,a) => (1-x)*a%193==1)=true ∧
    ratioJ.all (fun (x,a) => (1-x)*a%1489==1)=true ∧
    allGuards 193 ratioL=[7,31,168,72,2,37,101] ∧
    allGuards 1489 ratioJ=[146,803,402,372,1426,738,531] := by decide

theorem liveGradeSpend :
    4+1+1=6 ∧ 4+1+1+1=7 ∧ 4+7=11 ∧
    6+5=11 ∧ 8+3=11 ∧ 13+6=19 ∧ 16+3=19 := by decide

end RKCert.Research.ERK12.FixedPoleWindow
