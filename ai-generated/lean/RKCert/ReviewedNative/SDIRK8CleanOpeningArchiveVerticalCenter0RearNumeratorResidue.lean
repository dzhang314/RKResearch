module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! A 21-slot coefficient congruence for the paid center-zero
rear-pair numerator. No complement root, ordinary row, or determinant
claim is made by this read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable
open VerticalCenter2Coefficients (prime_int_zero)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerZeroRearNumeratorResidue : ZP := [0, 0, 0, 113, 159, 567, 892, 333, 1002, 242, 689, 727, 403, 44, 655, 533, 798, 718, 832, 0, 0]
private def numeratorCarry : ZP := [0, 0, 0, 28354870279022697, 26209890454806587, 3878593654746831, 9373267998972000, 675815561054389, 6464322757911674, 12958028801086766, 28061037426390105, 7110755033703007, 26973855871650443, 27003239156913844, 26533106592702227, 7962870306336765, 14133360211616174, 14368426493722126, 27796587859020968, 0, 0]

private theorem checked_rear_numerator :
    equalCheck (2^69) (centerZeroOrdinaryPair 2).x
      (.plus (.atom centerZeroRearNumeratorResidue) (.coeff 1031 (.atom numeratorCarry)))=true := by
  decide

theorem center_zero_rear_numerator_read {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    Packing.read g (centerZeroOrdinaryPair 2).x=eval centerZeroRearNumeratorResidue g := by
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g checked_rear_numerator

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
