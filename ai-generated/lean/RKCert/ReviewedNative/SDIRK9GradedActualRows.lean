module

public import RKCert.ReviewedNative.SDIRK9GradedRoleDischarge
public import RKCert.ReviewedNative.SDIRK9GradedScalarRoles

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

theorem actual_paid {K : Type*} [Field K] [CharZero K] (q z : K)
    (hq : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0) (hz : z^3-6*z^2+3*z+4=0) :
    Paid actualSymbols (scalar q z) :=
  ⟨zero_scalar q z,unit_scalar q z,all_original_zero q z hq hz⟩

end RKResearch.Certified.SDIRK9Graded
