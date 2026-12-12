module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleNumeratorRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleZ3Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1H1Factor

@[expose] public section

/-! One actual front middle numerator after the checked denominator
read. Its only possible complement term is the top degree slot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (prime_int_zero)

def centerOneMiddleX3Residue : ZP := [742, 991, 491, 354, 106, 260, 262, 1026, 968, 24, 762, 953, 348, 561, 42, 338, 61, 229, 996, 977, 356, 682, 345, 908, 333, 324, 228, 11, 577, 874, 303, 922, 575]
private def x3Carry : ZP := [-144, -159, -232, -155, -247, -241, 100814, 301350, 369977, 421228, 580576, 590906, 599061, 616117, 589139, 583693, 739562, 639976, 681847, 618675, 563671, 417158, 540601, 448217, 502587, 502081, 520103, 672168, 489209, 408617, 297253, 329125, 159808, 136751]
private def x3Expr : Expr := centerOnePaidMiddleX3WithZ (.atom centerOneMiddleZ3Residue)

private theorem x3_check :
    equalCheck 4398046511104 x3Expr
      (.plus (.atom centerOneMiddleX3Residue)
        (.plus (.times (.atom monicComplement) (.atom [317]))
          (.coeff 1031 (.atom x3Carry))))=true := by
  decide

theorem actual_center_one_middle_x3_residue {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    (archiveRawReducedDeck g (559:R) (1:R) 3).x=eval centerOneMiddleX3Residue g := by
  have h : (archiveRawReducedDeck g (559:R) (1:R) 3).x=Packing.read g x3Expr :=
    actual_center_one_paid_middle_x3_with_z_read f g (.atom centerOneMiddleZ3Residue)
      (actual_center_one_middle_z3_residue f g)
  have read : Packing.read g x3Expr=eval centerOneMiddleX3Residue g := by
    simpa only [Packing.read,root,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g x3_check
  exact h.trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
