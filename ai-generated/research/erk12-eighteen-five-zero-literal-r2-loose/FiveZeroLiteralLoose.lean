module

public import Init

@[expose] public section

namespace RKResearch.ERK12FiveZeroLiteralLoose

theorem twoRawFibres (first second spare : Nat)
    (hf : 2 ≤ first) (hs : 2 ≤ second)
    (hn : first+second+spare = 5) :
    (first-2)+(second-2)+spare ≤ 1 := by omega

theorem fiveInteriorPairs (modelRows zeroRows terminalRows : Nat)
    (hm : 10 ≤ modelRows) (hz : 1 ≤ zeroRows)
    (ht : 1 ≤ terminalRows) (hc : modelRows+zeroRows+terminalRows = 13) :
    zeroRows ≤ 2 ∧ modelRows ≤ 11 := by omega

theorem mixedProductGrade (clock : Nat) (hc : clock ≤ 1) :
    2+3+4+clock ≤ 11 := by omega

theorem fiveMomentNeedSeven (seen annihilator : Nat)
    (h : annihilator = 6) (hn : annihilator < seen) (hi : seen ≤ 7) :
    seen = 7 := by omega

#print axioms twoRawFibres
#print axioms fiveInteriorPairs
#print axioms mixedProductGrade
#print axioms fiveMomentNeedSeven

end RKResearch.ERK12FiveZeroLiteralLoose
