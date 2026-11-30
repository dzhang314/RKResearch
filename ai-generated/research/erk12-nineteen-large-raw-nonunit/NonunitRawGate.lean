module

public import Init

@[expose] public section

namespace RKResearch.ERK12NineteenNonunitRaw

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def d5 (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def subsets : List Int → List (List Int)
  | [] => [[]]
  | a::xs => let t := subsets xs; t ++ t.map (a::·)

def mulRoot (a : Int) : List Int → List Int
  | [] => []
  | x::xs => (-a*x)::go x xs
where
  go (prev : Int) : List Int → List Int
    | [] => [prev]
    | x::xs => (prev-a*x)::go x xs

def roots181 : List Int := [52,81,91,101,130]
def roots43 : List Int := [2,9,22,35,42]
def inv181 : List Int := [1,91,121,136,145,151]
def inv43 : List Int := [1,22,29,11,26,36]

def inv (l : List Int) (i : Nat) : Int := l[i-1]?.getD 0

def split (p : Nat) (roots inverses : List Int) : Bool :=
  (List.range (p-2)).all (fun j => p%(j+2)!=0) &&
  decide roots.Nodup && roots.length==5 &&
  (132:Int)%Int.ofNat p !=0 &&
  roots.all (fun x => x != 0 && x != 1 && d5 x % Int.ofNat p == 0) &&
  (List.range 6).all (fun j => (Int.ofNat (j+1)*inv inverses (j+1)) % Int.ofNat p == 1)

theorem fullSplits : split 181 roots181 inv181=true ∧ split 43 roots43 inv43=true := by decide

def integral (prime : Int) (invs : List Int) (mark : Nat)
    (roots : List Int) (x : Int) : Int :=
  let p := roots.foldl (fun f a => mulRoot a f) (List.replicate mark 0 ++ [1])
  (((List.range p.length).zip p).foldl
    (fun s (i,v) => s+v*x^(i+1)*inv invs (i+1)) 0) % prime

def firstValues : List Int :=
  ((subsets (0::roots181)).filter (fun a => decide (a.length≤4))).flatMap
    (fun a => roots181.map (integral 181 inv181 1 a))

def determinant (a : List Int) (x : Int) : Int :=
  let m1 := integral 43 inv43 1 a x
  let m2 := integral 43 inv43 2 a x
  let m3 := integral 43 inv43 3 a x
  (m1*m3-m2*m2)%43

def detValues : List Int :=
  ((subsets (0::roots43)).filter (fun a => decide (a.length≤2))).flatMap
    (fun a => roots43.map (determinant a))

theorem firstCheck : firstValues.length=285 ∧ firstValues.all (·!=0)=true ∧
    firstValues.foldl (fun a b => (a*b)%181) 1=141 := by decide

theorem determinantCheck : detValues.length=110 ∧ detValues.all (·!=0)=true ∧
    detValues.foldl (fun a b => (a*b)%43) 1=20 := by decide

#print axioms fullSplits
#print axioms firstCheck
#print axioms determinantCheck

end RKResearch.ERK12NineteenNonunitRaw
