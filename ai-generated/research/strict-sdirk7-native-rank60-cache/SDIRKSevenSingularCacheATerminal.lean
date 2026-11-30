module
public import SDIRKSevenSingularCacheData
meta import SDIRKSevenSingularCacheData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularCacheATerminal_checked : singularCacheTerminal true singularUnitsA singularCacheA=true := by
  native_decide

#print axioms singularCacheATerminal_checked

end RKResearch.Certified.MixedResidue.AAFour
end
