module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearWThird
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PositivePoleRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateSideTwoJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Contract the actual moving rear W modulo the fourth power.
The two minus signs, one in the normalized side and one in the
literal W factor, give the positive scale a₂(v)^2. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0Head (zeroE13)
open VerticalCenter0Sparse (kernelUpper)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private def rearColStencil (g v : R) : Kernels R :=
  addKernel (scaleKernel 4 VerticalCenter0Sparse.e23)
    (addKernel (scaleKernel (4*g*(v-v^3)) zeroE13)
      (addKernel (scaleKernel (g^2*(2*v^2+3*v^3)) (positiveRightWedge 0 3))
        (addKernel (scaleKernel (g^2*(2*v^2-3*v^3)) (positiveRightWedge 1 2))
          (scaleKernel (2*g^3*v^3) (positiveRightWedge 0 2)))))

/-- The 4-cleared signed physical projected side comes from
these five literal right polars. No kernel coordinate is inverted. -/
theorem center_zero_rear_projected_four_nil (g u v r s : R) (nil : v^4=0) :
    let K:=subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))
    scale 4 (fixedSideProjection g u v r s) = scale ((a2 v)^2)
      (add (scale 4 (Y g K VerticalCenter0Sparse.e23))
        (add (scale (4*g*(v-v^3)) (Y g K zeroE13))
          (add (scale (g^2*(2*v^2+3*v^3)) (Y g K (positiveRightWedge 0 3)))
            (add (scale (g^2*(2*v^2-3*v^3)) (Y g K (positiveRightWedge 1 2)))
              (scale (2*g^3*v^3) (Y g K (positiveRightWedge 0 2))))))) := by
  let K:=subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))
  let stencil:=rearColStencil g v
  let σ:= -((a2 v)^2)
  have same :
      kernelUpper (scaleKernel (4:R) (W g v))=kernelUpper (scaleKernel σ stencil) := by
    rw [center_zero_rear_w_four_cleared g v nil]
    funext i
    fin_cases i <;>
      simp [kernelUpper,σ,stencil,rearColStencil,centerZeroRearFourthCleared,scaleKernel,
        addKernel,VerticalCenter0Sparse.e23,zeroE13,positiveRightWedge,view,wedge]
  have front := Y_upper_entries_congr g K K _ _ rfl same
  rw [Y_scale_right,Y_scale_right] at front
  have eq : scale 4 (fixedSideProjection g u v r s)=scale (-1:R) (scale 4 (Y g K (W g v))) := by
    rw [fixed_side_projection_exterior]
    change scale 4 (scale (-1:R) (Y g K (W g v)))=_
    simp only [scale]
    congr 1 <;> ring
  rw [eq,front,scale_scale]
  have sign : (-1:R)*σ=(a2 v)^2 := by dsimp only [σ]; ring
  rw [sign]
  simp only [stencil,rearColStencil,Y_add_right,Y_scale_right,K]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
