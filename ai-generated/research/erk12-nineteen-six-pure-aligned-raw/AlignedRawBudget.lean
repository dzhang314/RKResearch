module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.AlignedRawBudget

/-- A single true pure dimension cannot pay an invariant intermediate
at grade six, including its right endpoint. -/
theorem pureRankOneInsufficient (fSmall fLarge target : Nat)
    (hUnit : fLarge = fSmall + 1)
    (hActualAdvance : target ≤ fLarge + (fLarge - fSmall))
    (hHermite : fLarge + 3 ≤ target) : False := by
  omega

/-- The terminal occupies a physical position even when its particular
pure read is zero. The extra active unit exterior consumes another
position, but can contribute at most one \(h\)-pool. -/
theorem fourPossibleHPools (s raw unit pools : Nat)
    (hSuffix : s ≤ 5) (hTerminalDebit : raw + unit + 1 ≤ s)
    (hCount : pools ≤ raw + unit) : pools ≤ 4 := by
  omega

/-- A raw compensation shares the last six with a protected living
terminal; all five living interior scores cannot be first seen there. -/
theorem anInteriorScoreIsEarly (slots raw unit interior : Nat)
    (hSlots : slots ≤ 6) (hRaw : 1 ≤ raw) (hUnit : 1 ≤ unit)
    (hSeparate : raw + unit + interior ≤ slots) : interior < 5 := by
  omega

end RKCert.Research.ERK12.AlignedRawBudget
