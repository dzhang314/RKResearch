module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddlePaidRead

@[expose] public section

/-! One actual middle denominator at center one, using only a
coefficient carry modulo 1031. No complement-root hypothesis. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneMiddleZ3Residue : ZP := [0, 0, 0, 0, 0, 450, 562, 382, 626, 685, 860, 284, 878, 740, 868, 478, 1000, 124, 963, 285, 139, 10, 909, 646, 548, 434, 91, 381, 638, 380, 183, 421, 317]
private def z3Carry : ZP := [0, 0, 0, 0, 0, -1062, -1102, -1586, -2121, -2148, -2776, -3750, -3257, -3301, -3500, -3565, -3491, -4139, -3637, -3264, -3092, -2678, -3402, -3178, -2933, -2844, -2223, -2354, -2122, -2101, -1993, -1124, -595]

private theorem center_one_z3_packed :
    equalCheck 68719476736 centerOnePaidMiddleZ3Expr
      (.plus (.atom centerOneMiddleZ3Residue) (.coeff 1031 (.atom z3Carry)))=true := by
  decide

theorem actual_center_one_middle_z3_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 3).z=eval centerOneMiddleZ3Residue g :=
  actual_center_one_paid_middle_z3_of_carry f g centerOneMiddleZ3Residue z3Carry center_one_z3_packed

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
