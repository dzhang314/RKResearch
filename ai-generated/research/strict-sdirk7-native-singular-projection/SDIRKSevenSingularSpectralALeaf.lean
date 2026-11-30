module
public import SDIRKSevenSingularSpectralAData
public meta import SDIRKSevenSingularSpectralAData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularProjectionA_checked : singularProjectionPassed true singularProjA=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularGapScaleA_checked : singularGapScalePassed true singularGapA=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularQuarticA2_checked : singularQuarticPassed singularProjA.stride2 singularGapA singularQuartA2 2=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularQuarticA1_checked : singularQuarticPassed singularProjA.stride1 singularGapA singularQuartA1 1=true := by native_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem singularQuarticA0_checked : singularQuarticPassed singularProjA.stride0 singularGapA singularQuartA0 0=true := by native_decide

end RKResearch.Certified.MixedResidue.AAFour
end
