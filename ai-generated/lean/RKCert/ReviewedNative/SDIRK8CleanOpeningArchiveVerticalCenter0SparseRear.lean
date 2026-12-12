module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Suffix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Sparse residue-zero rear inputs and the specialized ordinary
brackets. All identities hold integrally, before evaluation or
cancellation at a root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut IntegralWord GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def e23 : Kernels R := view ![0,0,1,0] ![0,0,0,1]

def zeroSideColumn (right : Bool) (g u : R) : Segre.Col R :=
  Y g (if right then W g u else J g u) e23

theorem W_center_zero (g : R) : W g (0:R)=scaleKernel (-(16:R)) e23 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,e23,rearHop,rearHead,a0,a1,a2,scaleKernel] <;> ring

private theorem twice_scale (a b : R) (p : Segre.Col R) :
    scale a (scale b p)=scale (a*b) p := by
  cases p
  simp [scale,mul_assoc]

theorem normalized_two_zero_scale (g u : R) :
    normalized g u (0:R) 2=scale (16:R) (zeroSideColumn false g u) := by
  change scale (-1) (Y g (J g u) (W g (0:R)))=scale (16:R) (Y g (J g u) e23)
  rw [W_center_zero,Y_scale_right,twice_scale]
  congr 1
  ring

theorem normalized_three_zero_scale (g u : R) :
    normalized g u (0:R) 3=scale (-(16:R)) (zeroSideColumn true g u) := by
  change Y g (W g u) (W g (0:R))=scale (-(16:R)) (Y g (W g u) e23)
  rw [W_center_zero,Y_scale_right]

theorem center_zero_head (g : R) (j : ℕ) (budget : j≤5) :
    signedArchiveFlow g (0:R) [] j=-(4:R)*(mass (j+3):R) := by
  rw [signed_archive_head_basis g (0:R) j (by omega)]
  ring

theorem center_zero_hop (g : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g (0:R) [none] j=
      -(4:R)*(mass (j+4):R)+4*g*(mass (j+3):R) := by
  rw [Moment.signed_prefix_hop,center_zero_head g (j+1) (by omega),center_zero_head g j (by omega)]
  rw [show j+1+3=j+4 by omega]
  ring

theorem center_zero_shift (g : R) (j : ℕ) :
    moment (verticalShiftQuot g (0:R) 0) j=
      -2*g^3*(mass (j+1):R)+6*g^2*(mass (j+2):R)-4*g*(mass (j+3):R) := by
  simp [verticalShiftQuot,moment,dotFour,basisMoment,Nat.add_assoc]
  ring

theorem center_zero_defect (g u : R) :
    -g*verticalRest (0:Fin 3) (0:R)*archiveRawNormalizedR g u 0 2=
      2*g*archiveRawNormalizedR g u 0 2 := by
  simp [verticalRest]
  ring

theorem center_zero_BE (q y : R) (B : CenterNodal R) :
    archiveCenterBE 0 (0:R) q y B=
      (-24*q+12*y)*B.main-12*B.oCorrection-(12*q-4*y)*B.eCorrection := by
  simp [archiveCenterBE,verticalBEQuot,archiveDividedBE,archiveBeta,archiveFeed,
    archiveRearD,archiveSignedCoefficients]
  ring

theorem center_zero_ZE (q y : R) (B : CenterNodal R) :
    archiveCenterZE 0 (0:R) q y B=
      y^2*archiveCenterBE 0 (0:R) q y B+12*(q-y)^3*B.main := by
  rw [center_zero_BE]
  simp [archiveCenterZE,verticalZEQuot,archiveDividedZE,archiveRearT,archiveRearPWithoutBeta,
    archiveSignedCoefficients,archiveFeed,archiveBeta]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
