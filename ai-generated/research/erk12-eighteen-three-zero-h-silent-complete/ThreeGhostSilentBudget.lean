module

public import Init

@[expose] public section
namespace RKResearch.ERK12ThreeGhostSilent

/-- Every full-chain common root loses at most one scalar numerator
zero, independently of the kind of physical detector. -/
theorem prefixBudget (head common reveals roots : Nat)
    (hh : common ≤ head) (hrev : head + 6 ≤ reveals)
    (hroot : reveals - common ≤ roots) :
    head + 5 - common < roots := by omega

theorem earlyGhostCount (g earlier later : Nat)
    (hg : 13 ≤ g) (hl : later ≤ 18 - g)
    (hcount : 9 ≤ earlier + later) : 4 ≤ earlier := by omega

theorem silentOriginHeadCount (labels living : Nat)
    (pairs : 2 * labels ≤ living) (silentEndpoints : living ≤ 13) :
    labels ≤ 6 := by omega

#print axioms prefixBudget
#print axioms earlyGhostCount
#print axioms silentOriginHeadCount

end RKResearch.ERK12ThreeGhostSilent
