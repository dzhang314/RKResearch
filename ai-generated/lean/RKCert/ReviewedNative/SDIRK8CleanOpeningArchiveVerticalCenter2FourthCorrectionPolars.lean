module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClearedTerminalRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The last correction is already in the paid normalized columns.
The two exterior contributions cancel literally. No inverse of
64, g, or a cofactor is needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Projected
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

private def correctionVector (g : R) : Vectors R := ![0,0,-12*g,4]

private theorem center_correction_wedge (g : R) :
    view (rearHop g (2:R)) (correctionVector g)=
      subKernel (scaleKernel (8*g) (J g (2:R))) (scaleKernel g (W g (2:R))) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [view,wedge,a0,a1,a2,rearHop,rearHead,correctionVector,J,W,baseHop,reducedClock,
      scaleKernel,subKernel] <;> ring

private theorem push_correction (g : R) :
    push (wordBasis g [none]) (correctionVector g)=fun i=>
      (-2*g*2*(2*2-1))*wordBasis g [none] i 2+4*(2-1)^2*wordBasis g [none] i 3 := by
  funext i
  change 0*wordBasis g [none] i 0+0*wordBasis g [none] i 1+
    (-12*g)*wordBasis g [none] i 2+4*wordBasis g [none] i 3=_
  ring

theorem fourth_correction_literal_polars (g u r₂ r₃ : R) :
    let k:=projectedWKernel g u r₂ r₃
    fourthCorrection g u (2:R) r₂ r₃=
      8*g*(Y g k (J g (2:R))).a-g*(Y g k (W g (2:R))).a := by
  let k:=projectedWKernel g u r₂ r₃
  let t:=wordBasis g [none]
  change skew k (push t (rearHop g (2:R)))
      (fun i=>(-2*g*2*(2*2-1))*t i 2+4*(2-1)^2*t i 3)=_
  rw [←push_correction g,←exterior_view]
  change (Y g k (view (rearHop g (2:R)) (correctionVector g))).a=_
  simp only [center_correction_wedge,Y_sub_right,Y_scale_right,scale,subColumn]
  rfl

theorem fourth_correction_literal_entries (g u : R)
    (q₀ : archiveRawNormalizedR g u (2:R) 0=0) (q₁ : archiveRawNormalizedR g u (2:R) 1=0) :
    let r:=archiveRawNormalizedR g u (2:R)
    let c:=normalized g u (2:R)
    fourthCorrection g u (2:R) (r 2) (r 3)=8*g*(r 2*(c 0).a+r 3*(c 1).a) := by
  let r:=archiveRawNormalizedR g u (2:R)
  let c:=normalized g u (2:R)
  let k:=projectedWKernel g u (r 2) (r 3)
  have hW : (Y g k (W g (2:R))).a=0 := by
    have h := (projected_fourth_polars g u (2:R)).1
    change (Y g k (W g (2:R))).a=r 0*(c 0).a+r 1*(c 1).a at h
    simpa only [r,q₀,q₁,zero_mul,add_zero] using h
  have hJ : (Y g k (J g (2:R))).a=r 2*(c 0).a+r 3*(c 1).a := by
    change (Y g (subKernel (scaleKernel (r 2) (J g u)) (scaleKernel (r 3) (W g u))) (J g (2:R))).a=_
    rw [Y_sub_left,Y_scale_left,Y_scale_left]
    change r 2*(Y g (J g u) (J g (2:R))).a-r 3*(Y g (W g u) (J g (2:R))).a=
      r 2*(Y g (J g u) (J g (2:R))).a+r 3*((-(1:R))*(Y g (W g u) (J g (2:R))).a)
    ring
  change fourthCorrection g u (2:R) (r 2) (r 3)=_
  rw [fourth_correction_literal_polars,hW,hJ,mul_zero,sub_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
