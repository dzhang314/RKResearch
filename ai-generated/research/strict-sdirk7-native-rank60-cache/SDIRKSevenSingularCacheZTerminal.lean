module
public import SDIRKSevenSingularCacheData
meta import SDIRKSevenSingularCacheData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularCacheZTerminal_checked : singularCacheTerminal false singularUnitsZ singularCacheZ=true := by
  native_decide

#print axioms singularCacheZTerminal_checked

end RKResearch.Certified.MixedResidue.AAFour
end
