module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ThreeCostWeightedTail

theorem shiftedOriginalBudget (m d : Nat)
    (hm : 1 ≤ m ∧ m ≤ 2) (hd : d ≤ 3) :
    m+d ≤ 5 := by omega

theorem remainingWordDegree (m d : Nat)
    (hd : 1 ≤ d) : (m+d-1)-m=d-1 := by omega

theorem terminalWordCosts :
    2+1=3 ∧ 1+2=3 ∧ 0+3=3 ∧
    6+5=11 ∧ 4+3=7 ∧ 19-1-1-1=16 := by decide

theorem quietFourthLast {i last : Nat} (suffix : i+3 ≥ last)
    (nonzeroTriple : i+3 ≤ last) : i+3=last := by omega

def differenceIdent (m : Int) : Bool :=
  ((m+2)^2-(m+1)*(m+3)==1) &&
  ((m+3)-(m+4)==(-1:Int))

theorem pivotArithmetic :
    ((List.range 4).all (fun m => differenceIdent m))=true := by decide

end RKCert.Research.ERK12.ThreeCostWeightedTail
