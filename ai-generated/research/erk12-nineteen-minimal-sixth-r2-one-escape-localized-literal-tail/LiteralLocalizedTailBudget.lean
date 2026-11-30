module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.LiteralLocalizedTailBudget

theorem actualQuartet (q last kept removed : Nat)
    (width : last = 19) (keptCount : kept = 3)
    (noRemoved : removed = 0) (remaining : last = q + kept + removed) :
    q = 16 := by omega

theorem causalSupportForcesCut (later : Nat) (cut : later ≤ 3)
    (tap : 3 ≤ later) : later = 3 := by omega

theorem earlierRevealBudget (earlier later zeroLabel : Nat)
    (count : earlier + later = 12) (lateCut : later ≤ 3)
    (zeroCount : zeroLabel ≤ 1) :
    8 ≤ earlier - zeroLabel := by omega

theorem threeGrades :
    1 + 1 + 1 = 3 ∧ 1 + 2 + 1 = 4 ∧
    6 + 1 + 4 = 11 := by decide

end RKCert.Research.ERK12.LiteralLocalizedTailBudget
