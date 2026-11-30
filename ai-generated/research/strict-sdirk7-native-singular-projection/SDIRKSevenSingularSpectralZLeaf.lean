module
public import SDIRKSevenSingularSpectralZData
public meta import SDIRKSevenSingularSpectralZData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularProjectionZ_checked : singularProjectionPassed false singularProjZ=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularGapScaleZ_checked : singularGapScalePassed false singularGapZ=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularQuarticZ2_checked : singularQuarticPassed singularProjZ.stride2 singularGapZ singularQuartZ2 2=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularQuarticZ1_checked : singularQuarticPassed singularProjZ.stride1 singularGapZ singularQuartZ1 1=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularQuarticZ0_checked : singularQuarticPassed singularProjZ.stride0 singularGapZ singularQuartZ0 0=true := by native_decide

end RKResearch.Certified.MixedResidue.AAFour
end
