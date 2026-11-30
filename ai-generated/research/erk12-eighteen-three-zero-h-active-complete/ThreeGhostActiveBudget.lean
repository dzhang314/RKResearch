module

public import Init

@[expose] public section
namespace RKResearch.ERK12ThreeGhostActive

/-- The one active raw clock consumes one rank in the ghost-free
coefficient room. -/
theorem exactTwoPure (k kmax activeRawLabels : Nat)
    (hs : 0 < activeRawLabels) (room : 5 - k + activeRawLabels ≤ 4)
    (hi : k ≤ kmax) (cap : kmax + activeRawLabels ≤ 3)
    (fixed : k ≤ 3) :
    k = 2 ∧ activeRawLabels = 1 := by
  omega

theorem earlyMeasuredCut (living raw : Nat)
    (hp : living + raw = 12) (hr : raw ≤ 2) :
    9 ≤ living - 1 := by omega

theorem quotientMeasuredCut (living : Nat)
    (hp : living + 1 = 11) : 9 ≤ living - 1 := by omega

theorem lateZeroNumerator (g early late : Nat)
    (hg : 13 ≤ g) (lateRoom : late ≤ 17 - g)
    (oneLoss : early ≤ 5 ∨ late + 1 ≤ 17 - g)
    (earlyRoom : early ≤ 6) : early + late ≤ 9 := by omega

#print axioms exactTwoPure
#print axioms earlyMeasuredCut
#print axioms quotientMeasuredCut
#print axioms lateZeroNumerator

end RKResearch.ERK12ThreeGhostActive
