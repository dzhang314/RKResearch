module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualSideEulerThird
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearWFourthRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ThirdGapScalars
import Mathlib.Tactic.Ring

@[expose] public section

/-! Join the separated Euler law and signed rear stencil on the
same actual frozen K. The exact centered zero enters as a
hypothesis from the characteristic-zero lifted ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Head (zeroE13)
open VerticalCenter0TwoJet
open VerticalCenter0Sparse (zeroSideColumn)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def actualFixedThirdGap (g u r s : R) : Segre.Col R :=
  let K:=subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))
  centerZeroThirdGap g (Y g K zeroE13) (Y g K (positiveRightWedge 0 3))
    (Y g K (positiveRightWedge 1 2)) (Y g K (positiveRightWedge 0 2))
    (negativeBoundaryPolar g K)

private def actualEulerFourRead (g v : R) (K : Kernels R) : Segre.Col R :=
  add (scale 6 (Y g K VerticalCenter0Sparse.e23))
    (add (scale (6*v*g) (Y g K zeroE13))
      (add (scale (3*v^2*g^2) (add (Y g K (positiveRightWedge 0 3))
        (Y g K (positiveRightWedge 1 2))))
        (scale (v^3*g^3) (add (negativeBoundaryPolar g K)
          (scale 2 (Y g K (positiveRightWedge 0 2)))))))

private theorem actual_euler_four_frozen (g v r s : R) (J₁ W₁ : Kernels R) :
    actualEulerFourRead g v (subKernel (scaleKernel r J₁) (scaleKernel s W₁))=
      subColumn (scale r (actualEulerFourRead g v J₁)) (scale s (actualEulerFourRead g v W₁)) := by
  simp only [actualEulerFourRead,Y_sub_left,Y_scale_left,negative_boundary_polar_frozen,add,scale,subColumn]
  congr 1 <;> ring

private theorem actual_diagonal_frozen (a v r s : R) (J₁ W₁ : Kernels R) :
    subColumn (scale r (centerZeroThirdDiag a v (Y a J₁ VerticalCenter0Sparse.e23)))
      (scale s (centerZeroThirdDiag a v (Y a W₁ VerticalCenter0Sparse.e23)))=
      centerZeroThirdDiag a v (Y a (subKernel (scaleKernel r J₁) (scaleKernel s W₁))
        VerticalCenter0Sparse.e23) := by
  simp only [centerZeroThirdDiag,Y_sub_left,Y_scale_left,subColumn,scale]
  congr 1 <;> ring

/-- Full signed third gap in the quartic quotient. The whole
equation is cleared; no inverse of 2, 3, or a is used here. -/
theorem actual_center_zero_fixed_third_gap_nil (a u v r s : R) (nil : v^4=0)
    (centered : Y a (subKernel (scaleKernel r (J a u)) (scaleKernel s (W a u)))
      VerticalCenter0Sparse.e23=⟨0,0,0⟩) :
    let g:=thirdEulerPoint a v
    scale 12 (fixedSideProjection g u v r s)=scale ((a2 v)^2*v^3) (actualFixedThirdGap g u r s) := by
  let g:=thirdEulerPoint a v
  let K:=subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))
  have Jstep : actualEulerFourRead g v (J g u)=
      centerZeroThirdDiag a v (Y a (J a u) VerticalCenter0Sparse.e23) :=
    actual_center_zero_side_euler_four_nil false a u v nil
  have Wstep : actualEulerFourRead g v (W g u)=
      centerZeroThirdDiag a v (Y a (W a u) VerticalCenter0Sparse.e23) :=
    actual_center_zero_side_euler_four_nil true a u v nil
  have z : actualEulerFourRead g v K=(⟨0,0,0⟩:Segre.Col R) := by
    change actualEulerFourRead g v (subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u)))=_
    rw [actual_euler_four_frozen,Jstep,Wstep,actual_diagonal_frozen,centered]
    simp only [centerZeroThirdDiag,mul_zero]
  have rear:=center_zero_rear_projected_four_nil g u v r s nil
  exact center_zero_rear_third_gap_of_zero_transport g v ((a2 v)^2) (fixedSideProjection g u v r s)
    (Y g K VerticalCenter0Sparse.e23) (Y g K zeroE13)
    (Y g K (positiveRightWedge 0 3)) (Y g K (positiveRightWedge 1 2))
    (Y g K (positiveRightWedge 0 2)) (negativeBoundaryPolar g K) rear z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
