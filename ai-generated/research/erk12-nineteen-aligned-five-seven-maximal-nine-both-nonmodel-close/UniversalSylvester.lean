module

public import Init

@[expose] public section

namespace RKResearch.ERK12.MaximalNineUniversalSylvester

set_option maxRecDepth 7000
set_option maxHeartbeats 12000000

abbrev Term := List Nat × Int
abbrev Poly := List Term

def monomial (co : Int) (a : Nat) (ls : List Nat) : Poly :=
  [(a :: (List.range 4).map (fun i => ls.count i), co)]

def prodPoly (a b : Poly) : Poly :=
  a.flatMap (fun (x,u) =>
    b.map (fun (y,v) => ((List.zip x y).map (fun (i,j) => i+j),u*v)))

def scale (c : Int) (a : Poly) : Poly := a.map (fun (e,u) => (e,c*u))

def permutations : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, a => a.flatMap (fun x =>
    (permutations n (a.filter (· != x))).map (fun b => x::b))

def inversions (a : List Nat) : Nat :=
  (((List.range a.length).flatMap (fun i =>
    (List.range a.length).map (fun j =>
      if i<j && a[i]?.getD 0 > a[j]?.getD 0 then (1 : Nat) else 0)))).sum

def coefC : List Poly := (List.range 4).map (fun i => monomial 1 0 [i])

def coefU : List Poly :=
  [monomial 3 2 [3] ++ monomial 4 1 [2] ++ monomial 6 0 [1],
   monomial 4 1 [3] ++ monomial 6 0 [2],
   monomial 6 0 [3]]

def shiftRow (r : List Poly) (i n : Nat) : List Poly :=
  List.replicate i [] ++ r ++ List.replicate (n-i) []

def rows : List (List Poly) :=
  (List.range 2).map (fun j => shiftRow coefC j 1) ++
  (List.range 3).map (fun j => shiftRow coefU j 2)

def determinantTerms : Poly :=
  (permutations 5 (List.range 5)).flatMap (fun p =>
    let factors := (List.zip (List.range 5) p).map (fun (i,j) =>
      ((rows[i]?.getD [])[j]?.getD []))
    scale (if inversions p % 2 = 0 then 1 else -1)
      (factors.foldl prodPoly (monomial 1 0 [])))

def phi : Poly :=
  monomial 27 6 [3,3] ++ monomial 72 5 [2,3] ++
  monomial 102 4 [1,3] ++ monomial 48 4 [2,2] ++
  monomial 152 3 [0,3] ++ monomial 136 3 [1,2] ++
  monomial 204 2 [0,2] ++ monomial 96 2 [1,1] ++
  monomial 288 1 [0,1] ++ monomial 216 0 [0,0]

def target : Poly := prodPoly (monomial 1 0 [3,3,3]) phi

def coefficient (f : Poly) (m : List Nat) : Int :=
  ((f.filter (fun (e,_) => e == m)).map Prod.snd).sum

def coefficientCheck : Bool :=
  let det := determinantTerms
  let rhs := target
  ((det++rhs).map Prod.fst).all (fun e => coefficient det e == coefficient rhs e)

theorem exactUniversalFactor : coefficientCheck = true := by decide

def p : Int := 100003
def roots : List Int := [1065,36075,50002,63929,98939]
def jacobi : List Int := [-1,20,-120,300,-330,132]

def eval (f : List Int) (x : Int) : Int :=
  ((List.range f.length).map (fun i => f[i]?.getD 0 * x^i)).sum

def fixedPrimeCheck : Bool :=
  (List.range 315).all (fun i => p % Int.ofNat (i+2) != 0) &&
  roots.length == 5 && roots.Nodup && (132 : Int) % p != 0 &&
  roots.all (fun x => x != 0 && x != 1 && eval jacobi x % p == 0)

theorem exactFixedSplit : fixedPrimeCheck = true := by decide

theorem exactDegreeBudgets :
    (8*3+3*14 : Nat) = 66 ∧ 6+3+3 = 12 ∧ 2+3 = 5 := by decide

end RKResearch.ERK12.MaximalNineUniversalSylvester
