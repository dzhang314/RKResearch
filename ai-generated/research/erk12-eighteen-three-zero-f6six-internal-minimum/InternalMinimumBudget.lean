module

public import Init

@[expose] public section
namespace RKResearch.ERK12ThreeZeroInternalMinimum

theorem literalPrefix (living raw : Nat)
    (hp : living + raw = 12) (oneLate : raw ≤ 2) :
    9 ≤ living - 1 := by omega

theorem mixedPrefix (living effectiveRaw : Nat)
    (rows : living = 9) (raw : effectiveRaw = 1) :
    9 ≤ living - 1 + effectiveRaw := by omega

theorem compressedPrefix (living : Nat) (hp : living + 1 = 11) :
    9 ≤ living - 1 := by omega

theorem gradeSixPurePools (j : Nat) (hj : j ≤ 5) :
    6 + j ≤ 11 := by omega

#print axioms literalPrefix
#print axioms mixedPrefix
#print axioms compressedPrefix
#print axioms gradeSixPurePools

end RKResearch.ERK12ThreeZeroInternalMinimum
