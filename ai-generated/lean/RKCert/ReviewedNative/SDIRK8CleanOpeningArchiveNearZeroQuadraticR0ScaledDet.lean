module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! A variable-only determinant scaling identity and the exact
positive first residual of the stock normalized columns. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

theorem quadratic_three_column_det_scale (s1 s2 s3 : R) (p q r : Segre.Col R) :
    Segre.det (scale s1 p) (scale s2 q) (scale s3 r)=(s1*s2*s3)*Segre.det p q r := by
  simp only [Segre.det,scale]
  ring

theorem quadratic_normalized_residual_zero_det (g u v : R) :
    quadraticNormalizedResidual g u v 0=
      Segre.det (normalized g u v 1) (normalized g u v 2) (normalized g u v 3) := rfl

theorem quadratic_scaled_r0_of_three_columns (g u v d : R) (p q r : Segre.Col R)
    (hp : p=scale (2*d) (normalized g u v 1))
    (hq : q=scale (2*d^6) (normalized g u v 2))
    (hr : r=scale (2*d^6) (normalized g u v 3)) :
    Segre.det p q r=(8*d^13)*quadraticNormalizedResidual g u v 0 := by
  rw [hp,hq,hr,quadratic_three_column_det_scale,quadratic_normalized_residual_zero_det]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
