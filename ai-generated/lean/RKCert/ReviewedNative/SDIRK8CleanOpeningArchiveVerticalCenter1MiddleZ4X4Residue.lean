module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleNumeratorRead

@[expose] public section

/-! Two individual prime carries for the actual rear middle pair,
with the second read reusing the checked first denominator. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneMiddleZ4Residue : ZP := [0, 0, 0, 0, 0, 0, 0, 0, 347, 939, 822, 720, 996, 842, 344, 110, 467, 181, 1028, 302, 240, 356, 647, 193, 811, 514, 483, 757, 517, 374]
def centerOneMiddleX4Residue : ZP := [0, 0, 0, 0, 0, 0, 0, 0, 347, 582, 99, 628, 628, 575, 391, 26, 921, 66, 99, 109, 14, 221, 812, 1001, 790, 639, 658, 1005, 800, 886, 283]
private def z4Carry : ZP := [0, 0, 0, 0, 0, 0, 0, -744, -1095, -1750, -1777, -2674, -2691, -3492, -3230, -2965, -1954, -2180, -2064, -2944, -2251, -2135, -2246, -2473, -2817, -1859, -1955, -1466, -1471, -994, -477]
private def x4Carry : ZP := [0, 0, 0, 0, 0, 0, 0, 0, 0, 807, 1552, 1948, 2648, 2587, 2780, 2341, 2847, 1828, 1962, 1519, 1806, 2077, 1720, 2011, 1805, 2306, 2175, 1592, 1663, 1217, 807, 404]

private theorem z4_check :
    equalCheck 68719476736 centerOnePaidMiddleZ4Expr
      (.plus (.atom centerOneMiddleZ4Residue) (.coeff 1031 (.atom z4Carry)))=true := by
  decide

theorem actual_center_one_middle_z4_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 4).z=eval centerOneMiddleZ4Residue g :=
  (actual_center_one_paid_middle_z4_read f g).trans
    (center_one_middle_read_of_prime_carry f g centerOnePaidMiddleZ4Expr
      centerOneMiddleZ4Residue z4Carry z4_check)

private def x4Expr : Expr := centerOnePaidMiddleX4WithZ (.atom centerOneMiddleZ4Residue)

private theorem x4_check :
    equalCheck 68719476736 x4Expr
      (.plus (.atom centerOneMiddleX4Residue) (.coeff 1031 (.atom x4Carry)))=true := by
  decide

theorem actual_center_one_middle_x4_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 4).x=eval centerOneMiddleX4Residue g := by
  have h : (archiveRawReducedDeck g (559:R) (1:R) 4).x=Packing.read g x4Expr :=
    actual_center_one_paid_middle_x4_with_z_read f g (.atom centerOneMiddleZ4Residue)
      (actual_center_one_middle_z4_residue f g)
  exact h.trans (center_one_middle_read_of_prime_carry f g x4Expr centerOneMiddleX4Residue x4Carry x4_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
