module

public import RKCert.ReviewedNative.SDIRK9GradedActualSymbols
public import RKCert.ReviewedNative.SDIRK9GradedActualShares
public import RKCert.ReviewedNative.SDIRK9GradedActualPayment
public import RKCert.ReviewedNative.SDIRK9GradedCanonicalTerms
public import RKCert.ReviewedNative.SDIRK9GradedRoleCoverage

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded
open IndexedBilinearReceipts

def casePaid (r : Role) : Bool :=
  agrees actualShares 40320 172 (r.terms actualSymbols) canonical (payment r)

end RKResearch.Certified.SDIRK9Graded
