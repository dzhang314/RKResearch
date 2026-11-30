module

public import Init

@[expose] public section

namespace RKResearch.ERK12FiveZeroPureCore

theorem oneExtraDirection (clock trueRank : Nat)
    (hc : 14 ≤ clock) (ht : trueRank ≤ 15) (hl : clock < trueRank) :
    clock = 14 ∧ trueRank = 15 := by omega

theorem jacobiRemainderDebit (quotient testDegree numeratorDegree : Nat)
    (hq : quotient ≤ 1) (ht : testDegree ≤ 3) (hn : numeratorDegree ≤ 6) :
    quotient+testDegree ≤ 4 ∧ numeratorDegree+1 ≤ 7 := by omega

theorem missingEarlyConstant (model extranodal anchor : Nat)
    (ha : anchor ≤ 1)
    (h : (model ≤ 4 ∧ extranodal ≤ 2) ∨
         (model ≤ 5 ∧ extranodal ≤ 1)) :
    model+extranodal+anchor < 8 := by omega

theorem exteriorFeatureCount (m contrasts features : Nat)
    (hm : 3 ≤ m) (hc : contrasts + (m-3) = 2)
    (hf : features+m+contrasts = 18) : features = 13 := by omega

theorem twoRawDonorCollision (a u t : Int)
    (ha : a = 2*t) (hu : u = 2*t) : a = u := by omega

#print axioms oneExtraDirection
#print axioms jacobiRemainderDebit
#print axioms missingEarlyConstant
#print axioms exteriorFeatureCount
#print axioms twoRawDonorCollision

end RKResearch.ERK12FiveZeroPureCore
