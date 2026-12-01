module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedSixHeadCoupledQuadratic

set_option maxRecDepth 6500
set_option maxHeartbeats 7000000

def roots : List Int := [64,163,240,317,416]
def fRoots : List Int := 0 :: roots
def D : List Int := [-1,20,-120,300,-330,132]
def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map (fun j =>
    ((List.range (j+1)).map (fun i => coeff a i*coeff b (j-i))).sum)

def I (a : List Int) (x : Int) (j : Nat) : Int :=
  (((List.range a.length).map (fun i =>
    coeff a i * x^(i+j+1) * (60 / Int.ofNat (i+j+1)))).sum) % 479

def factors (a : Int) : List (List Int) :=
  let u := fRoots.filter (fun r => r != a)
  [[1]] ++ (u.map (fun r => [-r,1])) ++
    (u.flatMap (fun r => (u.filter (fun t => r < t)).map (fun t => [r*t,-(r+t),1])))

def gate (P : List Int) (a x : Int) : Int :=
  let A := mul P [-a,1]
  let b0 := I A x 1
  let b1 := I A x 2
  ((List.range P.length).map (fun i =>
    (12 / Int.ofNat (i+2)) * coeff P i * b1^i * b0^(P.length-1-i))).sum % 479

def gates : List Int :=
  roots.flatMap (fun a => (roots++[1]).flatMap (fun x =>
    (factors a).map (fun P => gate P a x)))

theorem exactGateProduct :
    gates.length = 480 ∧ gates.foldl (fun a b => (a*b)%479) 1 = 326 := by decide

theorem splitFactorGuard :
    (((roots.foldl (fun a r => mul a [-r,1]) [1]).map (fun x => (132*x)%479)) =
      D.map (fun x => x%479)) ∧
    (132:Int)%479 ≠ 0 ∧ (60:Int)%479 ≠ 0 ∧ (12:Int)%479 ≠ 0 := by decide

theorem livingHeadCount (n labels extras : Nat)
    (hn : 17 ≤ n) (h : n ≤ labels+extras) (he : extras ≤ 7) :
    10 ≤ labels := by omega

theorem realGradeBudget : 2+4=6 ∧ 4+1=5 ∧ 5+1=6 ∧ 4+5=9 := by decide

end RKResearch.ERK12.AlignedSixHeadCoupledQuadratic
