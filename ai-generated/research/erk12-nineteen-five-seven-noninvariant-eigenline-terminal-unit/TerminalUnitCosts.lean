module

public import Init

@[expose] public section

namespace RKResearch.ERK12.FiveSevenNoninvariantEigenlineTerminal

theorem twoMeasureGradeCaps :
    7 + 3 = 10 ∧ 8 + 2 = 10 ∧ 6 + 3 ≤ 10 ∧
    7 + 2 ≤ 11 ∧ 6 + 1 + 2 ≤ 11 := by decide

theorem successorPoolCaps (rows : Nat) (h : rows ≤ 4) :
    rows - 1 ≤ 3 := by omega

theorem revealRefund (r a early core : Nat)
    (hp : early + a = 14) (ha : 1 ≤ a)
    (hc : core + r + (a - 1) ≤ 5) :
    7 + r ≤ early - core - 1 := by omega

theorem twoUnitReverseSlots (i j : Nat)
    (hprev : 2 ≤ i) (hij : i < j) (hj : j < 4) :
    i = 2 ∧ j = 3 := by omega

theorem twoMeasureUnitRatioConflict (r : Nat)
    (h0 : r = 0 + 2) (h1 : r = 1 + 2) : False := by omega

end RKResearch.ERK12.FiveSevenNoninvariantEigenlineTerminal
