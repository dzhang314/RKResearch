module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FirstRearProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Linear J/W combination in the two first-order rear reads.
The same signed front wedge controls both right crosses, so
vanishing of the calibrated Y column is sufficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Sparse (zeroMomentWedge)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

private theorem i38_mix_col_ext (a b : Segre.Col R) (ha : a.a=b.a) (hb : a.b=b.b)
    (hc : a.c=b.c) : a=b := by
  cases a; cases b; simp_all

def i38FirstFrontMix (g u y : R) (r : Fin 4→R) : Segre.Col R :=
  subColumn
    (scale (r 0*4) (zeroMomentWedge (i38RearFirstProject g y (baseHop g))
      (i38RearFirstProject g y (reducedClock g u))))
    (scale (r 1) (zeroMomentWedge (i38RearFirstProject g y (rearHop g u))
      (i38RearFirstProject g y (rearHead g u))))

private theorem i38_first_calibration_mix (g y s t : R) (p q : Segre.Col R) :
    i38RearFirstCalibrate g y (subColumn (scale s p) (scale t q))=
      subColumn (scale s (i38RearFirstCalibrate g y p)) (scale t (i38RearFirstCalibrate g y q)) := by
  simp only [i38RearFirstCalibrate,subColumn,scale,i38RearCalDot]
  apply i38_mix_col_ext <;> simp only <;> ring

theorem i38_y_first_front_mix (g u y : R) (nil : y^2=0) (r : Fin 4→R) :
    Y g (reducedFrontWedge g u r) (W g (1+y))=
      scale (-4*g^2*(1+4*y)) (i38RearFirstCalibrate g y (i38FirstFrontMix g u y r)) := by
  rw [i38_rear_W_first_basis g y nil,Y_scale_right]
  simp only [reducedFrontWedge,J,W,Y_sub_left,Y_scale_left,i38_y_first_rear_projection g y nil,
    i38FirstFrontMix,i38_first_calibration_mix]
  simp only [scale,subColumn]
  apply i38_mix_col_ext <;> simp only <;> ring

private theorem i38_right_cross_sub (T M : Kernels R) (p : Vectors R) (a b : Kernels R) :
    rightCross T M p (subKernel a b)=rightCross T M p a-rightCross T M p b := by
  simp only [rightCross,contract,subKernel]
  ring

private theorem i38_right_cross_scale (T M : Kernels R) (p : Vectors R) (a : Kernels R) (z : R) :
    rightCross T M p (scaleKernel z a)=z*rightCross T M p a := by
  simp only [rightCross,contract,scaleKernel]
  ring

theorem i38_right_cross_first_front_mix (g u y : R) (nil : y^2=0) (r : Fin 4→R) (s : MomentSlot) :
    rightCross (historicalKernel g .strict) (historicalKernel g s)
      (rearHop g (1+y)) (reducedFrontWedge g u r)=
      i38RearCalDot (zeroMomentWedge (i38RearHopFirstCovector g y .strict)
        (i38RearHopFirstCovector g y s)) (i38FirstFrontMix g u y r) := by
  simp only [reducedFrontWedge,J,W,i38_right_cross_scale,i38_right_cross_sub,
    i38_right_cross_first_rear_projection g y nil,i38FirstFrontMix,i38RearCalDot,
    subColumn,scale]
  ring

private theorem i38_first_mixed_scale_zero (s : R) (unit : IsUnit s) (p : Segre.Col R)
    (zero : scale s p=⟨0,0,0⟩) : p=⟨0,0,0⟩ := by
  obtain ⟨w,iw⟩:=isUnit_iff_exists_inv'.mp unit
  have peel (c : R) (h : s*c=0) : c=0 := by
    calc
      _=(w*s)*c := by rw [iw,one_mul]
      _=w*(s*c) := by rw [mul_assoc]
      _=_ := by rw [h,mul_zero]
  have a : p.a=0 := peel _ (congrArg Segre.Col.a zero)
  have b : p.b=0 := peel _ (congrArg Segre.Col.b zero)
  have c : p.c=0 := peel _ (congrArg Segre.Col.c zero)
  cases p
  simp_all

theorem i38_first_reduced_right_read_zero (g u y : R) (nil : y^2=0) (gUnit : IsUnit g)
    (two : IsUnit (2:R)) (r : Fin 4→R) (s : MomentSlot)
    (projected : Y g (reducedFrontWedge g u r) (W g (1+y))=⟨0,0,0⟩) :
    reducedRightRead g u (1+y) r (historicalWord s)=0 := by
  have four : IsUnit (4:R) := by
    rw [show (4:R)=(2:R)^2 by ring]
    exact two.pow 2
  have yUnit : IsUnit (1+4*y) := by
    refine isUnit_iff_exists_inv.mpr ⟨1-4*y,?_⟩
    linear_combination (-16:R)*nil
  have cUnit : IsUnit (-4*g^2*(1+4*y)) := (four.neg.mul (gUnit.pow 2)).mul yUnit
  rw [i38_y_first_front_mix g u y nil r] at projected
  have cal := i38_first_mixed_scale_zero _ cUnit _ projected
  have z := i38_rear_first_calibration_live g y nil gUnit _ cal
  change rightCross (FrontSlot.wordBasis g (historicalWord .strict)) (FrontSlot.wordBasis g (historicalWord s))
    (rearHop g (1+y)) (reducedFrontWedge g u r)=0
  rw [←historical_kernel_word g .strict,←historical_kernel_word g s,
    i38_right_cross_first_front_mix g u y nil r s,z]
  simp [i38RearCalDot]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
