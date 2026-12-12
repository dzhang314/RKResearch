module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearAZSplit

@[expose] public section

/-! One bounded shared center-zero rear component at a root
of h0. No ordinary rear row, omitted minor, or chart is checked. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable VerticalCenter0Record
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)
open IntegerPolyRootReplay

def centerZeroRearPrincipalRemainderBlocks : List ZP := [[964, 945, 108, 988, 582, 186], [452, 833, 56, 900, 45, 665], [983, 814, 92, 679, 708, 433], [705, 659, 461, 767, 492, 999], [651, 344, 711]]
def centerZeroRearPrincipalRemainder : ZP := centerZeroRearPrincipalRemainderBlocks.flatten
private def quotient : List ZP := [[569, 620, 512, 776, 716, 200], [812, 607, 24, 825, 622, 1029], [753, 821, 115, 12, 327, 431], [758, 191, 0, 0]]
private def carry : List ZP := [[-443, -992, -177181, 864466035, -1586928696494, 5227009650304], [1717357976133, 6845455581352, 14935366244000, 5950877225119, 12672751921515, 24532410328503], [31276581723009, 24775390090674, 31500922316026, 42065387048598, 28973560628667, 28594757460218], [45953888426591, 46196736312639, 47957098736763, 31670834022351, 43894171917496, 46604131910024], [40549436671336, 46823584216896, 49378897063118, 39740909547900, 34123503665857, 33448794010905], [31047245218728, 36946267868651, 30808797335308, 31969478807948, 34406990596410, 40850136810018], [31927060739997, 28319741119899, 25570369039278, 11414150047531, 9838136504404, 19083208210475], [17208452035165, 19572000260453, 14104600867792, 3457976414215, 4620905472119, 0], [0]]

private theorem checked_component :
    checkedModBlocks (2^62) 1031 centerZeroRearPrincipalExpr
      complementBlocks centerZeroRearPrincipalRemainderBlocks quotient carry=true := by
  decide

theorem center_zero_rear_principal_remainder {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    Packing.read g centerZeroRearPrincipalExpr=eval centerZeroRearPrincipalRemainder g :=
  read_mod_blocks g root (prime_int_zero f) checked_component

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
