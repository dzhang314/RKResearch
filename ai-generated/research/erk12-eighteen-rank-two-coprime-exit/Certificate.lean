module

public import Init

@[expose] public section

namespace RKResearch.ERK12RankTwoCoprimeExit

def D : List Int := [-1,20,-120,300,-330,132]
def coeff (v : List Int) (j : Int) : Int :=
  if j < 0 then 0 else v[j.toNat]?.getD 0

def deriv (v : List Int) : List Int :=
  (List.range (v.length - 1)).map fun i => (Int.ofNat i + 1) * (v[i+1]?.getD 0)

def DE (j : Nat) : Int :=
  let n := Int.ofNat j
  let p := deriv D
  let r := deriv p
  coeff r (n-1) - coeff r (n-2) + 2*coeff p n - 4*coeff p (n-1) + 40*coeff D n

theorem jacobiIdentity : (List.range 6).map DE = [0,0,0,0,0,0] := by decide
theorem endpoints : (coeff D 0,D.foldl (·+·) 0) = (-1,1) := by decide

def entryC (i j : Nat) : Int :=
  if j < 4 then if i = j+1 then 132 else 0 else -coeff D (Int.ofNat i)

def entryM (i j : Nat) : Int :=
  if i+1 = j then Int.ofNat j else 0

def comm (i j : Nat) : Int :=
  (List.range 5).foldl (fun sum r =>
    sum + entryM i r * entryC r j - entryC i r * entryM r j) 0

def expected (i j : Nat) : Int :=
  (if i=j then 132 else 0) - (if j=4 then coeff (deriv D) (Int.ofNat i) else 0)

theorem anchoredCommutator :
    (List.range 5).map (fun i => (List.range 5).map (comm i)) =
    (List.range 5).map (fun i => (List.range 5).map (expected i)) := by decide

def timesScaledX (v : List Int) : List Int :=
  (List.range 5).map fun i =>
    132 * coeff v (Int.ofNat i-1) - coeff v 4 * coeff D (Int.ofNat i)

def recoverXMScaled (v : List Int) : List Int :=
  (timesScaledX v).zipWith (fun a b => a-132*b) v

theorem derivativeEndpoints :
    (coeff (deriv D) 0,(deriv D).foldl (·+·) 0) = (20,20) := by decide

theorem endpointResidues :
    let p := deriv D
    (coeff (timesScaledX p) 4, coeff (recoverXMScaled p) 4,
     coeff (timesScaledX (recoverXMScaled p)) 4) =
    (132*330,-132*330,-(132*132*105)) := by decide

end RKResearch.ERK12RankTwoCoprimeExit

#print axioms RKResearch.ERK12RankTwoCoprimeExit.jacobiIdentity
#print axioms RKResearch.ERK12RankTwoCoprimeExit.anchoredCommutator

#print axioms RKResearch.ERK12RankTwoCoprimeExit.endpointResidues
