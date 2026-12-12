module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1FinalScaledMinor
public import RKCert.ReviewedNative.IntegerChunkedBezout
public import Mathlib.Algebra.Group.Units.Defs

@[expose] public section

/-! Separate checked Bézout at the exact scaled candidate, followed
by transport through the already proved actual scaled minor read.
No unit 4 premise, field division, or new complement root is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (prime_int_zero)

private def unitH1Blocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem unit_h1_blocks_exact : unitH1Blocks.flatten=monicComplement := by
  decide

def centerOneScaledOmittedMinorInverseBlocks : List ZP := [[44, 133, 903, 413, 443, 173], [985, 632, 624, 702, 919, 316], [781, 515, 681, 979, 156, 751], [306, 96, 301, 252, 775, 311], [179, 790, 167, 196, 506, 795], [890, 823, 602]]
def centerOneScaledOmittedMinorInverse : ZP := centerOneScaledOmittedMinorInverseBlocks.flatten
private def unitMultiplier : List ZP := [[730, 130, 922, 740, 719, 77], [493, 239, 270, 229, 653, 896], [692, 934, 981, 821, 683, 691], [569, 734, 792, 446, 444, 570], [38, 580, 395, 217, 836, 1016], [122, 23]]
private def unitCarry : List ZP := [[369, 545, 1841, 1744, 2747, 2684], [4181, 4395, 4601, 4627, 6531, 6239], [7574, 8197, 10437, 10406, 11050, 12236], [13087, 12833, 13571, 14030, 15579, 15107], [16286, 17323, 16759, 17419, 17313, 19816], [20024, 19683, 19632, 20510, 18975, 18073], [18370, 17520, 16484, 16308, 15304, 14744], [13744, 13140, 12952, 11532, 11012, 9684], [8897, 8984, 7383, 7094, 7054, 6099], [5293, 4085, 3688, 4084, 3590, 2984], [2402, 2064, 1546, 1000, 407]]

private theorem unit_check :
    Chunked.check 68719476736 1031 centerOneScaledOmittedMinorCandidateBlocks
      centerOneScaledOmittedMinorInverseBlocks unitH1Blocks unitMultiplier unitCarry=true := by
  decide

variable {R : Type*} [CommRing R]

theorem center_one_scaled_candidate_inverse_at_root (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) :
    eval centerOneScaledOmittedMinorCandidate g*eval centerOneScaledOmittedMinorInverse g=1 := by
  have eq:=Chunked.correct g unit_check
  have hh : eval unitH1Blocks.flatten g=0 := by rw [unit_h1_blocks_exact,root]
  change eval centerOneScaledOmittedMinorCandidate g*eval centerOneScaledOmittedMinorInverse g+
      eval unitH1Blocks.flatten g*eval unitMultiplier.flatten g=
    ((1031:ℤ):R)*eval unitCarry.flatten g+1 at eq
  rw [hh,zero_mul,add_zero,prime_int_zero f,zero_mul,zero_add] at eq
  exact eq

theorem center_one_scaled_candidate_unit_at_root (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) :
    IsUnit (eval centerOneScaledOmittedMinorCandidate g) :=
  isUnit_iff_exists_inv.mpr ⟨_,center_one_scaled_candidate_inverse_at_root f g root⟩

/-- This is the original unscaled actual omitted-three minor. Use
the inverse of the checked scaled candidate, multiplied by 4. -/
theorem actual_center_one_omitted_three_unit (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) :
    IsUnit (archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)) := by
  let m:=archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)
  let b:=eval centerOneScaledOmittedMinorInverse g
  change IsUnit m
  refine isUnit_iff_exists_inv.mpr ⟨4*b,?_⟩
  calc
    m*(4*b)=(m*4)*b := (mul_assoc m (4:R) b).symm
    _=(4*m)*b := by rw [mul_comm m (4:R)]
    _=eval centerOneScaledOmittedMinorCandidate g*b := by
      have match_ : 4*m=eval centerOneScaledOmittedMinorCandidate g :=
        actual_center_one_scaled_omitted_three_residue f g root
      rw [match_]
    _=1 := center_one_scaled_candidate_inverse_at_root f g root

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
