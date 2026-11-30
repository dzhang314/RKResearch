
module

public import BetaEtaCode

@[expose] public section
namespace ERKPhysical.BetaTables

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem alphaXNonzeroCode : noZero 3840=true := by decide +kernel
theorem alphaYNonzeroCode : noZero 4936=true := by decide +kernel
theorem pairTapNonzeroCode : noZero 787=true := by decide +kernel

theorem etaNumerBeforeX : ((BIDs[0]!)[1]!)[13]! =687 := by decide +kernel
theorem etaNumerBeforeY : ((BIDs[1]!)[1]!)[14]! =3985 := by decide +kernel
theorem secondFreshXAddress : ((BIDs[1]!)[1]!)[14]! =wID 1 2 8 := by decide +kernel

#print axioms alphaXNonzeroCode
#print axioms pairTapNonzeroCode
end ERKPhysical.BetaTables

