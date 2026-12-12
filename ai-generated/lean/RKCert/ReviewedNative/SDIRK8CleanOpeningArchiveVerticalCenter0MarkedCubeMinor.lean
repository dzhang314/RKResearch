module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MarkedCube

@[expose] public section

/-! Apply the existing [2,2,5] ordinary row weight to the actual
marked cube witness. This is the first factor, not a conclusion
about the remaining determinant or the deeper slot-four peel. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter2Suffix

variable {R : Type*} [CommRing R]

theorem center_zero_actual_minor_cube_factor (g u v h0 h1 : R)
    (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) :
    archiveCenterMinor 0 g u v ((3:Fin 4).succAbove)=
      v^27*incidenceDet (factoredOrdinaryRow 0 (v^3) g v (archiveCleanForwardNumerator u)
        (2+4*u) (centerZeroCubeDeck g u v h0 h1) (centerZeroDefect g u v)) := by
  have deck:=center_zero_actual_deck_cube_scale g u v h0 h1 e0 e1
  have eq:=factor_ordinary_det 0 (v^3) g v (archiveCleanForwardNumerator u)
    (2+4*u) (centerZeroCubeDeck g u v h0 h1) (archiveRawReducedRho g u v) (centerZeroDefect g u v)
  rw [←omit_three_eq]
  simp only [archiveCenterMinor,archiveRawCenterRow,deck]
  simpa only [centerZeroDefect,←pow_mul] using eq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
