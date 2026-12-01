module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedSixHeadReflectedCubic

set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

def roots : List Int := [64,163,240,317,416]
def jacobi : List Int := [-1,20,-120,300,-330,132]
def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def eval (a : List Int) (x : Int) : Int :=
  ((List.range a.length).map (fun i => coeff a i*x^i)).sum

def reflected : Bool :=
  (List.range 6).all (fun i =>
    eval jacobi (1-Int.ofNat i) == -eval jacobi (Int.ofNat i))

def split : Bool :=
  roots.length == 5 && roots.Nodup && (132 : Int) % 479 != 0 &&
    roots.all (fun x => x != 0 && x != 1 && eval jacobi x % 479 == 0)

theorem exactReflectionAndSplit : reflected = true ∧ split = true := by decide

def subsets : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, r::s => (subsets k s).map (fun z => r::z) ++ subsets (k+1) s

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i * coeff b (j-i))).sum)

def gate (rs : List Int) (x : Int) : Int :=
  let a := rs.foldl (fun b r => mul b [1-r,-1]) [1]
  ((List.range a.length).map (fun j =>
    coeff a j * (60 / Int.ofNat (j+2)) * x^(j+2))).sum % 479

def gates : List Int :=
  (subsets 3 roots).flatMap (fun rs =>
    ((roots++[1]).filter (fun x => rs.all (fun r => (x+r-1)%479 != 0))).map (gate rs))

theorem exactGateProduct :
    gates.length = 30 ∧ gates.foldl (fun a b => (a*b)%479) 1 = 158 := by decide

end RKResearch.ERK12.AlignedSixHeadReflectedCubic
