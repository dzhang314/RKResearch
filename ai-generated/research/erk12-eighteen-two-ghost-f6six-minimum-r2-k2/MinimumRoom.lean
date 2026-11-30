module

public import Init

@[expose] public section
namespace RKResearch.ERK12MinimumRankTwo

theorem measuredGrades (w e7 e8 e9 : Nat) (hw : w=5)
    (h7 : 18 = e7+w-1) (h8 : 18 = e8+w-2) (h9 : 18 = e9+w-3) :
    e7=14 ∧ e8=15 ∧ e9=16 := by omega

theorem onePairOnly (members : Nat) (hmin : 2≤members)
    (hroom : members-1+1≤2) : members=2 := by omega

theorem tooManyOffMarker (features capacity : Nat)
    (hf : features=14) (hc : capacity≤12) : capacity<features-1 := by omega

end RKResearch.ERK12MinimumRankTwo

#print axioms RKResearch.ERK12MinimumRankTwo.measuredGrades
#print axioms RKResearch.ERK12MinimumRankTwo.onePairOnly
#print axioms RKResearch.ERK12MinimumRankTwo.tooManyOffMarker
