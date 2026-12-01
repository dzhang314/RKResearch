module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedFiveSevenTerminalAliases

def D : List Int := [-1,20,-120,300,-330,132]
def H : List Int := [-1,21,-140,420,-630,462,-132]
def K : List Int := [0,-21,280,-1260,2520,-2310,792]
def U : List Int := [-1,-5,-2,-3,5,5]
def V : List Int := [-2,-2,-6,-3,-2,3]

def mulCoeff (a b : List Int) (n : Nat) : Int :=
  ((List.range (n+1)).map (fun i =>
    (a[i]?.getD 0) * (b[n-i]?.getD 0))).sum

theorem coprimeReceipt :
    ((List.range 12).map (fun i => (mulCoeff U H i + mulCoeff V K i) % 13))
    = [1,0,0,0,0,0,0,0,0,0,0,0] := by decide

theorem normalizedCoefficients :
    ((List.range 7).map (fun i => mulCoeff [1,-1] D i)) = H ∧
    ((List.range 6).map (fun i => (Int.ofNat (i+2)) * (K[i+1]?.getD 0))) =
      (D.map (fun d => 42*d)) := by decide

theorem degreeAndUnitGuards :
    H.length = 7 ∧ K.length = 7 ∧
    (H[6]?.getD 0) % 13 ≠ 0 ∧ (K[6]?.getD 0) % 13 ≠ 0 ∧
    D.sum = 1 ∧ K.sum = 1 := by decide

theorem aliasRankBudget (g k : Nat) (hg : g = 6+k) (hk : k ≤ 5) :
    g - (12-g) = 2*k ∧ (g+1)-2*k = 13-g := by omega

theorem oneHoleRevealBudget (r localLoss : Nat)
    (hr : r ≤ 7) (hl : localLoss ≤ 4) :
    6+r ≤ (18-localLoss)-(7-r)-1 := by omega

end RKResearch.ERK12.AlignedFiveSevenTerminalAliases
