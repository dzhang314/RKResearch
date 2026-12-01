module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedSixHeadConstantCubic

set_option maxRecDepth 6500
set_option maxHeartbeats 7000000

def roots : List Int := [64,163,240,317,416]
def D : List Int := [-1,20,-120,300,-330,132]
def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i*coeff b (j-i))).sum)

def subsets : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, r::s => (subsets k s).map (fun z => r::z) ++ subsets (k+1) s

def gate (x : Int) (rs : List Int) : Int :=
  let a := rs.foldl (fun b r => mul b [-r,1]) [1]
  (((List.range a.length).map (fun i =>
    coeff a i * x^(i+2) * (60 / Int.ofNat (i+2)))).sum) % 479

def gates : List Int :=
  (roots++[1]).flatMap (fun x =>
    (List.range 5).flatMap (fun k =>
      (subsets k ((0::roots).filter (fun r => r != x))).map (fun rs => gate x rs)))

theorem fixedFactorProducts :
    gates.length = 212 ∧ gates.foldl (fun a b => (a*b)%479) 1 = 73 := by decide

def scaledIntegral (a : List Int) : Int :=
  ((List.range a.length).map (fun i =>
    coeff a i * (27720 / Int.ofNat (i+1)))).sum

theorem exactEndpoints :
    coeff D 0 = -1 ∧ D.sum = 1 ∧
    scaledIntegral D = 0 ∧ scaledIntegral (mul D D) = 1320 := by decide

end RKResearch.ERK12.AlignedSixHeadConstantCubic
