module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidSuffixRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! One actual center-one suffix coordinate (X3*X4),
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

def centerOneSuffixS2ResidueBlocks : List ZP := [[154, 753, 220, 789, 206, 570], [951, 216, 807, 847, 423, 849], [469, 909, 722, 200, 299, 536], [322, 218, 51, 470, 255, 391], [147, 924, 963, 241, 821, 453], [958, 1009, 139]]
def centerOneSuffixS2Residue : ZP := centerOneSuffixS2ResidueBlocks.flatten
private def quotient : List ZP := [[805, 272, 47, 908, 560, 480], [509, 581, 309, 265, 151, 980], [480, 21, 340, 199, 27, 94], [492, 619, 681, 454, 71, 326], [14, 267, 624, 258, 186, 858]]
private def carry : List ZP := [[-364, -525, -745, -1026, -1500, -2006], [-1706, -2343, -2578, -1451, -2030, -2377], [-1843, -2312, -2180, -2869, -2365, -1957], [-2594, -2314, -2901, -3406, -2886, -2171], [-1475, -2687, -2134, -1459, -1979, -1087], [-266, -1105, -817, -1129, 343, 843], [-25, 991, 456, 314, 828, 647], [1212, 639, 1423, 2545, 1999, 2302], [1712, -29, 993, 1362, 1756, 2031], [1846, 1641, 1827, 1472, 1430, 1371], [1141, 648, 157]]

private theorem s2_check :
    checkedModBlocks 68719476736 1031 (centerOnePaidSuffixProducts 2)
      hBlocks centerOneSuffixS2ResidueBlocks quotient carry=true := by
  decide

theorem actual_center_one_x_suffix_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).x*(p 4).x=eval centerOneSuffixS2Residue g := by
  have root' : eval hBlocks.flatten g=0 := by rw [h_blocks_exact,root]
  exact (actual_center_one_paid_suffix_x_product f g root).trans
    (read_mod_blocks g root' (prime_int_zero f) s2_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
