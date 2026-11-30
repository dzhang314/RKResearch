module
public import SDIRKSevenSimpleGhostData
public meta import SDIRKSevenSimpleGhostData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

-- Z/Z already has a separate unconditional native proof.
theorem simpleGhostAZ : simpleGhostPassed true false simpleGhostExactAZ=true := by native_decide
theorem simpleGhostZG : simpleGhostPassed false true simpleGhostExactZG=true := by native_decide
theorem simpleGhostAG : simpleGhostPassed true true simpleGhostExactAG=true := by native_decide

#print axioms simpleGhostAZ
#print axioms simpleGhostZG
#print axioms simpleGhostAG
end RKResearch.Certified.MixedResidue.AAFour
end
