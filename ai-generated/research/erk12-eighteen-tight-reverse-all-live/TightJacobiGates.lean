module

public import Init

@[expose] public section

namespace RKCert.ERK12EighteenTightJacobi
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def roots43 : List Int := [2,9,22,35,42]
def roots2267 : List Int := [412,790,1234,1300,1419]

def d5 (x : Int) : Int :=
  -42 + 840*x - 5040*x^2 + 12600*x^3 - 13860*x^4 + 5544*x^5
def j5 (x : Int) : Int :=
  -6 + 105*x - 560*x^2 + 1260*x^3 - 1260*x^4 + 462*x^5

def cat {α : Type} : List α → List α → List α
  | [], ys => ys
  | x::xs, ys => x :: cat xs ys

def each {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x::xs => f x :: each f xs

def collect {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x::xs => cat (f x) (collect f xs)

def keep {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x::xs => if p x then x :: keep p xs else keep p xs

def mulFold (p : Int) : List Int → Int
  | [] => 1
  | x::xs => x * mulFold p xs % p

def pairs (xs : List Int) : List (Int × Int) :=
  match xs with
  | [] => []
  | a::rest => cat (each (fun b => (a,b)) rest) (pairs rest)

def triples (xs : List Int) : List (Int × Int × Int) :=
  match xs with
  | [] => []
  | a::rest => cat (each (fun (b,c) => (a,b,c)) (pairs rest)) (triples rest)

def quad (a b : Int) : List Int := [a*b,-(a+b),1]
def cubic (a b c : Int) : List Int :=
  [-(a*b*c),a*b+a*c+b*c,-(a+b+c),1]

-- All relevant primitive denominators 2,…,6 divide 60.
def evalPrim60 (m : Nat) (x : Int) : Nat → List Int → Int
  | _, [] => 0
  | j, c::cs =>
    c * Int.ofNat (60/(j+m+1)) * x^(j+m+1) +
      evalPrim60 m x (j+1) cs

def test (p x : Int) (poly : List Int) : Int :=
  let f := evalPrim60 1 x 0 poly % p
  let g := evalPrim60 2 x 0 poly % p
  (f*f+g*g)%p

def endpointTests : List Int :=
  let sites := cat roots43 [1]
  collect (fun (a,b) =>
    collect (fun t => each (fun x => test 43 x (cubic a b t)) sites)
      (keep (fun t => t != a && t != b) sites)) (pairs (0::roots43))

def originTests : List Int :=
  collect (fun x =>
    let rs := keep (· != x) roots2267
    cat (each (fun (a,b) => test 2267 x (quad a b)) (pairs rs))
      (each (fun (a,b,c) => test 2267 x (cubic a b c)) (triples rs))) roots2267

theorem endpointProduct :
    (each (fun x => d5 x % 43) roots43) = [0,0,0,0,0] ∧
    5544%43 ≠ (0:Int) ∧ endpointTests.length = 390 ∧
    mulFold 43 endpointTests = 12 := by decide

theorem originProduct :
    (each (fun x => j5 x % 2267) roots2267) = [0,0,0,0,0] ∧
    462%2267 ≠ (0:Int) ∧ originTests.length = 50 ∧
    mulFold 2267 originTests = 226 := by decide

end RKCert.ERK12EighteenTightJacobi
