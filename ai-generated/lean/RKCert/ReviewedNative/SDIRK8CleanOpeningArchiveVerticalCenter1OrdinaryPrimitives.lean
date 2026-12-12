module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenterRow
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three signed terminal reads and two brackets for the
ordinary center-one rows. All identities are ring-polynomial;
the doubled ZE does not divide by 2 or by a row coordinate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegralWord ArchiveQ0

variable {R : Type*} [CommRing R]

/-- The bare head used for the E correction, before either suffix mark. -/
theorem center_one_head (g : R) (j : ℕ) (budget : j≤5) :
    signedArchiveFlow g (1:R) [] j=2*g*(mass (j+2):R) := by
  rw [signed_archive_head_basis g (1:R) j (by omega)]
  ring

/-- The strict hop used for the main H read. -/
theorem center_one_hop (g : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g (1:R) [none] j=
      2*g*(mass (j+3):R)-2*g^2*(mass (j+2):R) := by
  rw [Moment.signed_prefix_hop,center_one_head g (j+1) (by omega),
    center_one_head g j (by omega)]
  change 2*g*(mass (j+3):R)-g*(2*g*(mass (j+2):R))=_
  ring

/-- The signed J source is the literal divided vertical shift, not a
linearized replacement of the ordinary rear term. -/
theorem center_one_shift (g : R) (j : ℕ) :
    moment (verticalShiftQuot g (1:R) 1) j=
      2*g^3*(mass (j+1):R)-2*(mass (j+4):R) := by
  simp [verticalShiftQuot,moment,dotFour,basisMoment,Nat.add_assoc]
  ring

theorem center_one_defect (g u : R) :
    -g*verticalRest (1:Fin 3) (1:R)*archiveRawNormalizedR g u 1 2=
      g*archiveRawNormalizedR g u 1 2 := by
  simp [verticalRest]
  ring

theorem center_one_BE (q y : R) (n : CenterNodal R) :
    archiveCenterBE 1 (1:R) q y n=
      (-44*q+24*y)*n.main+24*n.oCorrection+(24*q-12*y)*n.eCorrection := by
  simp [archiveCenterBE,verticalBEQuot,archiveDividedBE,archiveBeta,archiveFeed,
    archiveRearD,archiveSignedCoefficients]
  ring

/-- The two E/O terms cancel in the doubled combination. The two
ZE positions in each signed minor term will carry a common factor 4. -/
theorem center_one_double_ZE (q y : R) (n : CenterNodal R) :
    2*archiveCenterZE 1 (1:R) q y n=
      q*y*archiveCenterBE 1 (1:R) q y n+
        4*(y-q)*(y-2*q)*(y-3*q)*n.main := by
  rw [center_one_BE]
  simp [archiveCenterZE,verticalZEQuot,archiveDividedZE,archiveRearT,archiveRearPWithoutBeta,
    archiveSignedCoefficients,archiveFeed,archiveBeta]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
