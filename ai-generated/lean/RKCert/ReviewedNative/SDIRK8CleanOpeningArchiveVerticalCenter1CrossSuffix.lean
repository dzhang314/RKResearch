module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidSuffixRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! One actual center-one suffix coordinate (Z3*X4 + X3*Z4),
at a root of the unchanged monic complement. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)

private def hBlocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h_blocks_exact : hBlocks.flatten=monicComplement := by
  decide

def centerOneSuffixS1ResidueBlocks : List ZP := [[882, 402, 770, 739, 858, 287], [363, 898, 182, 922, 892, 507], [1, 679, 388, 625, 66, 734], [895, 181, 364, 65, 302, 665], [860, 680, 487, 694, 910, 761], [975, 116, 5]]
def centerOneSuffixS1Residue : ZP := centerOneSuffixS1ResidueBlocks.flatten
private def quotient : List ZP := [[299, 249, 849, 671, 131, 841], [88, 591, 304, 455, 707, 34], [445, 617, 69, 729, 789, 250], [825, 113, 153, 736, 1000, 431], [174, 325, 581, 684, 975, 14]]
private def carry : List ZP := [[-136, -262, -727, -1055, -1369, -1771], [-1785, -2354, -1737, -1327, -1320, -630], [-1202, -1059, -888, -2036, -766, -1243], [-495, 1110, 48, 1256, 245, -419], [812, -92, 83, 859, 1265, 2282], [1597, 2333, 3254, 2548, 4978, 5388], [5010, 5761, 4321, 5815, 6415, 6305], [4592, 4392, 3799, 4426, 3475, 4190], [2892, 3118, 3055, 2670, 2913, 3255], [2747, 2723, 2290, 1861, 2078, 1626], [1165, 594, 87]]

private theorem s1_check :
    checkedModBlocks 68719476736 1031 (centerOnePaidSuffixProducts 1)
      hBlocks centerOneSuffixS1ResidueBlocks quotient carry=true := by
  decide

theorem actual_center_one_cross_suffix_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).z*(p 4).x+(p 3).x*(p 4).z=eval centerOneSuffixS1Residue g := by
  have root' : eval hBlocks.flatten g=0 := by rw [h_blocks_exact,root]
  exact (actual_center_one_paid_suffix_cross_product f g root).trans
    (read_mod_blocks g root' (prime_int_zero f) s1_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
