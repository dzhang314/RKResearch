module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidSuffixRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! Only the actual center-one product of the two middle denominators
is reduced, at a root of the unchanged monic complement. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)

private def hBlocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h_blocks_exact : hBlocks.flatten=monicComplement := by
  decide

def centerOneSuffixS0ResidueBlocks : List ZP := [[545, 413, 509, 1003, 493, 7], [892, 536, 666, 266, 822, 417], [571, 959, 553, 539, 929, 108], [561, 447, 98, 861, 878, 75], [942, 642, 15, 1018, 449, 927], [913, 869, 190]]
def centerOneSuffixS0Residue : ZP := centerOneSuffixS0ResidueBlocks.flatten
private def quotient : List ZP := [[740, 340, 395, 26, 597, 982], [1004, 75, 350, 282, 80, 494], [903, 774, 825, 739, 405, 265], [217, 992, 439, 283, 62, 414], [1004, 92, 386, 504, 1024]]
private def carry : List ZP := [[-335, -523, -889, -819, -1314, -1780], [-2088, -2302, -2613, -2582, -3081, -2689], [-3297, -3740, -3759, -3984, -4715, -3757], [-3131, -3255, -3738, -3328, -3016, -2688], [-3091, -2771, -3235, -2993, -3849, -5132], [-3379, -2744, -1731, -1900, -1295, -1939], [-521, -378, -407, -922, 444, -377], [-708, -1092, -1396, -513, -83, -319], [-1468, -178, 147, 266, -176, -212], [140, 299, -94, -310, 143, 262], [193, 114]]

private theorem s0_check :
    checkedModBlocks 68719476736 1031 (centerOnePaidSuffixProducts 0)
      hBlocks centerOneSuffixS0ResidueBlocks quotient carry=true := by
  decide

theorem actual_center_one_z_product_suffix_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).z*(p 4).z=eval centerOneSuffixS0Residue g := by
  have root' : eval hBlocks.flatten g=0 := by rw [h_blocks_exact,root]
  exact (actual_center_one_paid_suffix_z_product f g).trans
    (read_mod_blocks g root' (prime_int_zero f) s0_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
