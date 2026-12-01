module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedSixHeadVariableCubic

set_option maxRecDepth 7500
set_option maxHeartbeats 9000000

def roots181 : List Int := [52,81,91,101,130]
def roots479 : List Int := [64,163,240,317,416]
def jacobi : List Int := [-1,20,-120,300,-330,132]

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def eval (a : List Int) (x : Int) : Int :=
  ((List.range a.length).map (fun i => coeff a i * x^i)).sum

def rootCheck (p : Int) (roots : List Int) : Bool :=
  roots.length == 5 && roots.Nodup && (132 : Int) % p != 0 &&
    roots.all (fun x => x != 0 && x != 1 && eval jacobi x % p == 0)

theorem splitJacobi : rootCheck 181 roots181 = true ∧ rootCheck 479 roots479 = true := by
  decide

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i * coeff b (j-i))).sum)

def subsets : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, r::s => (subsets k s).map (fun z => r::z) ++ subsets (k+1) s

def moment (xs : List Int) (x : Int) (m : Nat) : Int :=
  let a := xs.foldl (fun b r => mul b [-r,1]) [1]
  ((List.range a.length).map (fun i =>
    coeff a i * x^(i+m+1) * (60 / Int.ofNat (i+m+1)))).sum

def det2 (z : List Int) (x : Int) : Int :=
  let a := moment z x 1
  let b := moment z x 2
  let c := moment z x 3
  a*c-b*b

def det3 (z : List Int) (x : Int) : Int :=
  let a := moment z x 1
  let b := moment z x 2
  let c := moment z x 3
  let d := moment z x 4
  let e := moment z x 5
  a*(c*e-d*d)-b*(b*e-c*d)+c*(b*d-c*c)

def hankel (k : Nat) (det : List Int → Int → Int) : List Int :=
  (roots181 ++ [1]).flatMap (fun x =>
    (List.range k).flatMap (fun j =>
      (subsets j ((0 :: roots181).filter (· != x))).map (fun z => det z x % 181)))

def linearAtFixed : List Int :=
  (subsets 3 roots479).flatMap (fun z =>
    ((roots479 ++ [1]).filter (fun x => !z.contains x)).flatMap (fun x =>
      (((0 :: roots479) ++ [1]).filter (· != x)).map (fun e =>
          (moment z x 2 - e * moment z x 1) % 479)))

def twoReceivers : List Int :=
  (subsets 3 roots479).flatMap (fun z =>
    ((roots479 ++ [1]).filter (fun x => !z.contains x)).flatMap (fun x =>
      ((roots479 ++ [1]).filter (· != x)).map (fun y =>
        (moment z x 1 * moment z y 2 - moment z x 2 * moment z y 1) % 479)))

def product (p : Int) (xs : List Int) : Int := xs.foldl (fun a b => (a*b)%p) 1

theorem fixedHankelGates :
    (hankel 3 det2).length = 102 ∧ product 181 (hankel 3 det2) = 96 ∧
    (hankel 1 det3).length = 6 ∧ product 181 (hankel 1 det3) = 59 := by
  decide

theorem fixedLinearGates :
    linearAtFixed.length = 180 ∧ product 479 linearAtFixed = 172 ∧
    twoReceivers.length = 150 ∧ product 479 twoReceivers = 309 := by
  decide

end RKResearch.ERK12.AlignedSixHeadVariableCubic
