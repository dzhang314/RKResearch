module

public import RKCert.ReviewedNative.SDIRK9GradedAllArithmetic
public import RKCert.ReviewedNative.SDIRK9GradedAllStructure
public import RKCert.ReviewedNative.SDIRK9GradedActualValues

@[expose] public section

/-! Each original dense role vanishes at a single simultaneous pair of
tower roots. The finite coverage proof and the share-denominator proof
are independent of the interpretation of those roles as tree operations. -/
namespace RKResearch.Certified.SDIRK9Graded
open IndexedBilinearReceipts

theorem all_original_zero {K : Type*} [Field K] [CharZero K] (q z : K)
    (hq : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0) (hz : z^3-6*z^2+3*z+4=0) :
    CoveredRoles (fun g=>IndexedBilinearReceipts.read (scalar q z) (g.terms actualSymbols)=0) :=
  all_roles_paid.imp fun g h =>
    agrees_sound actualShares 40320 172 (by decide) (fun i=>(basis i).value q z) (zero_basis q z)
      (g.terms actualSymbols) canonical (payment g) h (every_canonical_vanish q z hq hz (payment g).index)

end RKResearch.Certified.SDIRK9Graded
