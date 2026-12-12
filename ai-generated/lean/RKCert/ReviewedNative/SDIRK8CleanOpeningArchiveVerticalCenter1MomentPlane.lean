module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPlane
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three factorial moments seen by the center-one rear kernel.
The signed plane identity is exact in the clean quadratic algebra.
It does not assert a lift or any congruence with an actual diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Sparse (zeroMomentConst zeroMomentLinear zeroMomentSquare
  zeroMomentClockCoeffs zeroMomentHeadCoeffs center_zero_rear_hop_line)
open VerticalCenter1Model (centerOneCubic)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

/-- Projection against the moment columns m_(i+2), m_(i+3), m_(i+4). -/
def oneMomentProject (p : Vectors R) : Segre.Col R :=
  ⟨20160*p 0+6720*p 1+1680*p 2+336*p 3,
    6720*p 0+1680*p 1+336*p 2+56*p 3,
    1680*p 0+336*p 1+56*p 2+8*p 3⟩

def oneMomentCombine (g : R) (t : Segre.Col R) : Segre.Col R :=
  add (add (scale t.a (oneMomentProject zeroMomentConst))
    (scale t.b (oneMomentProject (zeroMomentLinear g))))
    (scale t.c (oneMomentProject (zeroMomentSquare g)))

def oneMomentKernelCoeffs (g : R) : Segre.Col R :=
  ⟨1-15*g+90*g^2-210*g^3,-15+180*g-630*g^2,90-630*g⟩

omit [CommRing R] in
private theorem one_col_ext (a b : Segre.Col R) (ha : a.a=b.a) (hb : a.b=b.b) (hc : a.c=b.c) :
    a=b := by
  cases a
  cases b
  simp_all

/-- Translate the kernel 1−15t+90t²−210t³ into t−g, before cancellation. -/
theorem center_one_projected_moment_kernel (g : R) :
    scale (210:R) (oneMomentProject (baseHop g))=
      oneMomentCombine g (oneMomentKernelCoeffs g) := by
  apply one_col_ext
  all_goals simp [oneMomentProject,baseHop,oneMomentCombine,oneMomentKernelCoeffs,
    zeroMomentConst,zeroMomentLinear,zeroMomentSquare,add,scale]
  all_goals ring

private theorem center_one_project_reduced_clock (g u : R) :
    oneMomentProject (reducedClock g u)=oneMomentCombine g (zeroMomentClockCoeffs g u) := by
  apply one_col_ext
  all_goals simp [oneMomentProject,reducedClock,oneMomentCombine,zeroMomentClockCoeffs,
    zeroMomentConst,zeroMomentLinear,zeroMomentSquare,add,scale]
  all_goals ring

private theorem center_one_head_shifted (g u : R) (clean : u^2=1+2*u) (i : Fin 4) :
    rearHead g u i=(zeroMomentHeadCoeffs g u).a*zeroMomentConst i+
      (zeroMomentHeadCoeffs g u).b*zeroMomentLinear g i+
      (zeroMomentHeadCoeffs g u).c*zeroMomentSquare g i := by
  fin_cases i
  · change a0 g u=2*g^2*(3*u-2)*1+(-2*g*(3*u-2)*(u-2))*(-g)+(4*(u-2))*g^2
    unfold a0
    linear_combination (2*g^2*(u-2))*clean
  · change a1 g u=2*g^2*(3*u-2)*0+(-2*g*(3*u-2)*(u-2))*1+(4*(u-2))*(-2*g)
    unfold a1
    linear_combination (-4*g*(u-2))*clean
  · change a2 u=2*g^2*(3*u-2)*0+(-2*g*(3*u-2)*(u-2))*0+(4*(u-2))*1
    unfold a2
    linear_combination (2*(u-2))*clean
  · change (0:R)=2*g^2*(3*u-2)*0+(-2*g*(3*u-2)*(u-2))*0+(4*(u-2))*0
    simp only [mul_zero,add_zero]

private theorem center_one_project_rear_head (g u : R) (clean : u^2=1+2*u) :
    oneMomentProject (rearHead g u)=oneMomentCombine g (zeroMomentHeadCoeffs g u) := by
  apply one_col_ext
  all_goals simp only [oneMomentProject,oneMomentCombine,add,scale,center_one_head_shifted g u clean]
  all_goals ring

theorem center_one_projected_hop_line (g u : R) (clean : u^2=1+2*u) :
    oneMomentProject (rearHop g u)=
      add (scale (4*(u-2)) (oneMomentProject (baseHop g)))
        (scale (-(2*g*(3*u-2))) (oneMomentProject (reducedClock g u))) := by
  apply one_col_ext
  all_goals simp only [oneMomentProject,add,scale,center_zero_rear_hop_line g u clean]
  all_goals ring

private theorem det_scale_first (s : R) (a b c : Segre.Col R) :
    Segre.det (scale s a) b c=s*Segre.det a b c := by
  simp only [Segre.det,scale]
  ring

private theorem det_moment_combine (g : R) (a b c : Segre.Col R) :
    Segre.det (oneMomentCombine g a) (oneMomentCombine g b) (oneMomentCombine g c)=
      Segre.det (oneMomentProject zeroMomentConst) (oneMomentProject (zeroMomentLinear g))
        (oneMomentProject (zeroMomentSquare g))*Segre.det a b c := by
  simp only [oneMomentCombine,Segre.det,add,scale]
  ring

private theorem center_one_signed_coeff_factor (g u : R) (clean : u^2=1+2*u) :
    (7:R)*Segre.det (oneMomentKernelCoeffs g) (zeroMomentClockCoeffs g u)
      (zeroMomentHeadCoeffs g u)= -2*g*(8*u+3)*centerOneCubic u g := by
  let L:=oneMomentKernelCoeffs g
  have sk : (3*u-2)*(u-2)=7-2*u := by linear_combination 3*clean
  have kk : (u-2)*((3*u-2)*(u-2)-2)=5*u-12 := by
    rw [sk]
    linear_combination (-2)*clean
  have first : Segre.det (oneMomentKernelCoeffs g) (zeroMomentClockCoeffs g u)
      (zeroMomentHeadCoeffs g u)=
      2*g*((u-2)*((3*u-2)*(u-2)-2)*L.a+
        g*((3*u-2)*(u-2)*L.b+g*(3*u-2)*L.c)) := by
    simp only [Segre.det,zeroMomentClockCoeffs,zeroMomentHeadCoeffs,L]
    ring
  have coeff : (5*u-12)*L.a+g*((7-2*u)*L.b+g*(3*u-2)*L.c)=
      (5*u-12)+(75-45*u)*g+360*u*g^2-210*(8*u+3)*g^3 := by
    simp only [L,oneMomentKernelCoeffs]
    ring
  rw [first,kk,sk,coeff]
  unfold centerOneCubic
  linear_combination (2*g*(888-5880*g+8640*g^2))*clean

/-- The signed 1470 multiple uses the actual clean front kernels. -/
theorem center_one_projected_plane_factor (g u : R) (clean : u^2=1+2*u) :
    (1470:R)*Segre.det (oneMomentProject (baseHop g)) (oneMomentProject (reducedClock g u))
      (oneMomentProject (rearHead g u))=
      -2*g*(8*u+3)*centerOneCubic u g*
        Segre.det (oneMomentProject zeroMomentConst) (oneMomentProject (zeroMomentLinear g))
          (oneMomentProject (zeroMomentSquare g)) := by
  calc
    _=(7:R)*Segre.det (scale (210:R) (oneMomentProject (baseHop g)))
        (oneMomentProject (reducedClock g u)) (oneMomentProject (rearHead g u)) := by
      rw [det_scale_first]
      ring
    _=_ := by
      rw [center_one_projected_moment_kernel,center_one_project_reduced_clock,
        center_one_project_rear_head g u clean,det_moment_combine]
      have short:=center_one_signed_coeff_factor g u clean
      linear_combination
        (Segre.det (oneMomentProject zeroMomentConst) (oneMomentProject (zeroMomentLinear g))
          (oneMomentProject (zeroMomentSquare g)))*short

theorem center_one_projected_plane_zero [IsDomain R] [CharZero R] (g u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u g=0) :
    Segre.det (oneMomentProject (baseHop g)) (oneMomentProject (reducedClock g u))
      (oneMomentProject (rearHead g u))=0 := by
  have h:=center_one_projected_plane_factor g u clean
  rw [root,mul_zero,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
