module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0DeckExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0H0Data

@[expose] public section

/-! Only the z3*z4 suffix product of the actual center-zero deck,
reduced at a root of the literal monic complement. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable VerticalCenter0Record VerticalCenter2Coefficients
open IntegerPolyRootReplay

def centerZeroZProdRemainderBlocks : List ZP := [[866, 246, 306, 810, 600, 811], [713, 734, 937, 750, 655, 773], [409, 208, 324, 883, 35, 278], [401, 616, 514, 297, 803, 1020], [829, 714, 952]]
def centerZeroZProdRemainder : ZP := centerZeroZProdRemainderBlocks.flatten
private def quotient : List ZP := [[201, 857, 841, 221, 464, 253], [3, 305, 253, 645, 640, 763], [685, 891, 952, 142, 975, 550], [419, 557, 54, 900, 0, 0], [0, 0, 0]]
private def carry : List ZP := [[-157, -846, -1487, -1384, 513570287, 2067204391], [3423497414, 5057131426, 8191841396, 12790235885, 18712454230, 26486074567], [35317412470, 44030280538, 55518107268, 69605128026, 84383474077, 99152077302], [116535970858, 133729240531, 151332074220, 167775225084, 185875068802, 201535145491], [216043906837, 227341487254, 236771566773, 240119297938, 241957468249, 240768969795], [237068652919, 227859491387, 217164481392, 202882807523, 186438099152, 168998954726], [152471379398, 134301114596, 114811187378, 95364589409, 78275026785, 62004174709], [46524015153, 33631855454, 23754423175, 15802697866, 8939282272, 3830098054], [1095367038, 155979756, 0, 0, 0, 0]]

private theorem checked_side :
    checkedModBlocks (2^54) 1031 (centerZeroSuffixProducts 0)
      complementBlocks centerZeroZProdRemainderBlocks quotient carry=true := by
  decide

theorem actual_center_zero_z_suffix_remainder {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) 0
    (p 3).z*(p 4).z=eval centerZeroZProdRemainder g := by
  have read : Packing.read g (centerZeroSuffixProducts 0)=eval centerZeroZProdRemainder g :=
    read_mod_blocks g root (prime_int_zero f) checked_side
  exact (actual_center_zero_suffix_product_exprs f g).1.trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
