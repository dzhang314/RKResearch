module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.AffineQuietCounts

theorem bankCounts (quiet core : Nat) (hq : quiet = 6) (hc : core = 1) :
    quiet-core=5 ∧ quiet-core-1=4 := by omega

theorem effectiveRootDropsOne (quiet core : Nat) (hq : quiet = 7) (hc : core = 1) :
    quiet-core=6 ∧ quiet-core-1=5 := by omega

theorem paidMasks :
    3+3=6 ∧ 3+2=5 ∧ 5+1=6 ∧ 5+6=11 ∧
    4+7=11 ∧ 3+8=11 ∧ 4+4=8 := by decide

end RKCert.Research.ERK12.AffineQuietCounts
