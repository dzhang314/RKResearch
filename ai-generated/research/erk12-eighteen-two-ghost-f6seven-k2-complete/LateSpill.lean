module

public import Init

@[expose] public section
namespace RKResearch.ERK12TwoGhostLargerPure

/-- The forward analogue of a lagged Hermite debit: the target consists
of the whole current pure bank and advances of an invariant intermediate.
The advances of the previous bank already lie in the current bank. -/
theorem intermediateForwardBudget
    (grade previous intermediate current target : Nat)
    (upper : target ≤ current + (intermediate - previous))
    (nested : previous ≤ intermediate)
    (hermite : intermediate + grade / 2 ≤ target) :
    grade / 2 ≤ current - previous := by
  omega

theorem lowLabelBudget (labels livingHeads : Nat)
    (eachPair : 2 * labels ≤ livingHeads)
    (terminalSilent : livingHeads ≤ 15) :
    labels ≤ 7 := by
  omega

theorem lateRawBudget (g earlier later : Nat)
    (hg : 13 ≤ g) (slots : later ≤ 18 - g)
    (headSupport : 10 ≤ earlier + later) :
    5 ≤ earlier := by
  omega

theorem zeroNumeratorLateGhost (g early late : Nat)
    (hg : 13 ≤ g) (fixedRoots : early ≤ 6)
    (silentTerminal : late ≤ 17 - g) :
    early + late ≤ 10 := by
  omega

/-- Each common model node can consume at most one excess reveal;
the remaining numerator roots exceed its grade-six degree bound. -/
theorem commonDegeneracyBudget (reveals common roots : Nat)
    (hrev : 9 ≤ reveals) (hcom : common ≤ 3)
    (paidRoots : reveals - common ≤ roots) :
    8 - common < roots := by
  omega

#print axioms intermediateForwardBudget
#print axioms lowLabelBudget
#print axioms lateRawBudget
#print axioms zeroNumeratorLateGhost
#print axioms commonDegeneracyBudget

end RKResearch.ERK12TwoGhostLargerPure
