module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.EigenTailBudget

/-- Common readout at one nonzero scalar interval fixes each tested clock. -/
theorem commonClockOfTwoMeasures {K : Type} [Mul K] [Zero K] [One K]
    (cancel : ∀ c : K, c ≠ 0 → ∀ x y : K, x * c = y * c → x = y)
    (y0 y1 y2 a : K) (ha : a ≠ 0)
    (h0 : y0 * a = 1) (h1 : y1 * a = 1) (h2 : y2 * a = 1) :
    y0 = y1 ∧ y1 = y2 := by
  exact ⟨cancel a ha y0 y1 (h0.trans h1.symm),
    cancel a ha y1 y2 (h1.trans h2.symm)⟩

theorem equalClockDifferentOffsets (q : Int) (h0 : 4 - q = 0)
    (h1 : 3 - q = 0) : False := by
  omega

theorem lastBetaAfterDormantDeletion (endIndex : Nat)
    (floor : 17 ≤ endIndex) (earlier : endIndex < 18) : endIndex = 17 := by
  omega

theorem paidTwoMeasureSlots (g i : Nat) (hg : g = 6) (hi : i ≤ 4) :
    g + i + 1 ≤ 11 ∧ g + i + 1 + 1 ≤ 12 := by
  omega

theorem closingOriginalReveals (r d0 early core : Nat)
    (hr : r ≤ 6) (he : early + 5 + d0 = 18)
    (hu : core + d0 ≤ 6 - r) :
    6 + r ≤ early - core - 1 := by
  omega

end RKCert.Research.ERK12.EigenTailBudget
