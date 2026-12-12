module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FactorChecked
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The fixed three-moment projection of the clean front pair at
the center-zero cubic. The one signed scalar factor below replaces
all three expanded wedge divisibilities. No lifted root, valuation,
or congruence with the actual diagonal is asserted by this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns VerticalCenter0Model
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

/-- Projection of the coefficients of t^i against the three moment
columns with entries m_(i+3), m_(i+4), m_(i+5), in that order. -/
def zeroMomentProject (p : Vectors R) : Segre.Col R :=
  ⟨6720*p 0+1680*p 1+336*p 2+56*p 3,
    1680*p 0+336*p 1+56*p 2+8*p 3,
    336*p 0+56*p 1+8*p 2+p 3⟩

def zeroMomentConst : Vectors R := ![1,0,0,0]
def zeroMomentLinear (g : R) : Vectors R := ![-g,1,0,0]
def zeroMomentSquare (g : R) : Vectors R := ![g^2,-2*g,1,0]

def zeroMomentCombine (g : R) (t : Segre.Col R) : Segre.Col R :=
  add (add (scale t.a (zeroMomentProject zeroMomentConst))
    (scale t.b (zeroMomentProject (zeroMomentLinear g))))
    (scale t.c (zeroMomentProject (zeroMomentSquare g)))

def zeroMomentKernelCoeffs (g : R) : Segre.Col R :=
  ⟨1-18*g+126*g^2-336*g^3,-18+252*g-1008*g^2,126-1008*g⟩

def zeroMomentClockCoeffs (g u : R) : Segre.Col R := ⟨0,-g,u-2⟩

def zeroMomentHeadCoeffs (g u : R) : Segre.Col R :=
  ⟨2*g^2*(3*u-2),-2*g*(3*u-2)*(u-2),4*(u-2)⟩

omit [CommRing R] in
private theorem zero_col_ext (a b : Segre.Col R) (ha : a.a=b.a) (hb : a.b=b.b) (hc : a.c=b.c) :
    a=b := by
  cases a
  cases b
  simp_all

/-- Translate the fixed kernel 1−18t+126t²−336t³ into t−g.
The identity is integral, before any cancellation of 336. -/
theorem center_zero_projected_moment_kernel (g : R) :
    scale (336:R) (zeroMomentProject (baseHop g))=
      zeroMomentCombine g (zeroMomentKernelCoeffs g) := by
  apply zero_col_ext
  all_goals simp [zeroMomentProject,baseHop,zeroMomentCombine,zeroMomentKernelCoeffs,
    zeroMomentConst,zeroMomentLinear,zeroMomentSquare,add,scale]
  all_goals ring

private theorem center_zero_project_reduced_clock (g u : R) :
    zeroMomentProject (reducedClock g u)=zeroMomentCombine g (zeroMomentClockCoeffs g u) := by
  apply zero_col_ext
  all_goals simp [zeroMomentProject,reducedClock,zeroMomentCombine,zeroMomentClockCoeffs,
    zeroMomentConst,zeroMomentLinear,zeroMomentSquare,add,scale]
  all_goals ring

private theorem center_zero_head_shifted (g u : R) (clean : u^2=1+2*u) (i : Fin 4) :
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

private theorem center_zero_project_rear_head (g u : R) (clean : u^2=1+2*u) :
    zeroMomentProject (rearHead g u)=zeroMomentCombine g (zeroMomentHeadCoeffs g u) := by
  apply zero_col_ext
  all_goals simp only [zeroMomentProject,zeroMomentCombine,add,scale,center_zero_head_shifted g u clean]
  all_goals ring

/-- In the coefficient vector for r=t−g, the left row pair
shares the line r·h=4(u−2)r³−2g(3u−2)q. -/
theorem center_zero_rear_hop_line (g u : R) (clean : u^2=1+2*u) (i : Fin 4) :
    rearHop g u i=4*(u-2)*baseHop g i-2*g*(3*u-2)*reducedClock g u i := by
  fin_cases i
  · change -g*a0 g u=4*(u-2)*(-g^3)-2*g*(3*u-2)*(g^2*(u-1))
    unfold a0
    linear_combination (-2*g^3*(u-2))*clean
  · change a0 g u-g*a1 g u=4*(u-2)*(3*g^2)-2*g*(3*u-2)*(g*(3-2*u))
    unfold a0 a1
    linear_combination (6*g^2*(u-2))*clean
  · change a1 g u-g*a2 u=4*(u-2)*(-3*g)-2*g*(3*u-2)*(u-2)
    unfold a1 a2
    linear_combination (-6*g*(u-2))*clean
  · change a2 u=4*(u-2)*1-2*g*(3*u-2)*0
    unfold a2
    linear_combination (2*(u-2))*clean

theorem center_zero_projected_hop_line (g u : R) (clean : u^2=1+2*u) :
    zeroMomentProject (rearHop g u)=
      add (scale (4*(u-2)) (zeroMomentProject (baseHop g)))
        (scale (-(2*g*(3*u-2))) (zeroMomentProject (reducedClock g u))) := by
  apply zero_col_ext
  all_goals simp only [zeroMomentProject,add,scale,center_zero_rear_hop_line g u clean]
  all_goals ring

private theorem det_scale_first (s : R) (a b c : Segre.Col R) :
    Segre.det (scale s a) b c=s*Segre.det a b c := by
  simp only [Segre.det,scale]
  ring

private theorem det_moment_combine (g : R) (a b c : Segre.Col R) :
    Segre.det (zeroMomentCombine g a) (zeroMomentCombine g b) (zeroMomentCombine g c)=
      Segre.det (zeroMomentProject zeroMomentConst) (zeroMomentProject (zeroMomentLinear g))
        (zeroMomentProject (zeroMomentSquare g))*Segre.det a b c := by
  simp only [zeroMomentCombine,Segre.det,add,scale]
  ring

private theorem center_zero_signed_coeff_factor (g u : R) (clean : u^2=1+2*u) :
    (7:R)*Segre.det (zeroMomentKernelCoeffs g) (zeroMomentClockCoeffs g u)
      (zeroMomentHeadCoeffs g u)= -2*g*(8*u+3)*centerZeroCubic u g := by
  let L:=zeroMomentKernelCoeffs g
  have sk : (3*u-2)*(u-2)=7-2*u := by linear_combination 3*clean
  have kk : (u-2)*((3*u-2)*(u-2)-2)=5*u-12 := by
    rw [sk]
    linear_combination (-2)*clean
  have first : Segre.det (zeroMomentKernelCoeffs g) (zeroMomentClockCoeffs g u)
      (zeroMomentHeadCoeffs g u)=
      2*g*((u-2)*((3*u-2)*(u-2)-2)*L.a+
        g*((3*u-2)*(u-2)*L.b+g*(3*u-2)*L.c)) := by
    simp only [Segre.det,zeroMomentClockCoeffs,zeroMomentHeadCoeffs,L]
    ring
  have coeff : (5*u-12)*L.a+g*((7-2*u)*L.b+g*(3*u-2)*L.c)=
      (5*u-12)+(90-54*u)*g+504*u*g^2-336*(8*u+3)*g^3 := by
    simp only [L,zeroMomentKernelCoeffs]
    ring
  rw [first,kk,sk,coeff]
  unfold centerZeroCubic
  linear_combination (2*g*(888-7056*g+12096*g^2))*clean

/-- The signed 2352 multiple uses the same two front kernels as
the actual archived exterior row. It needs only the clean quadratic. -/
theorem center_zero_projected_plane_factor (g u : R) (clean : u^2=1+2*u) :
    (2352:R)*Segre.det (zeroMomentProject (baseHop g)) (zeroMomentProject (reducedClock g u))
      (zeroMomentProject (rearHead g u))=
      -2*g*(8*u+3)*centerZeroCubic u g*
        Segre.det (zeroMomentProject zeroMomentConst) (zeroMomentProject (zeroMomentLinear g))
          (zeroMomentProject (zeroMomentSquare g)) := by
  calc
    _=(7:R)*Segre.det (scale (336:R) (zeroMomentProject (baseHop g)))
        (zeroMomentProject (reducedClock g u)) (zeroMomentProject (rearHead g u)) := by
      rw [det_scale_first]
      ring
    _=_ := by
      rw [center_zero_projected_moment_kernel,center_zero_project_reduced_clock,
        center_zero_project_rear_head g u clean,det_moment_combine]
      have short := center_zero_signed_coeff_factor g u clean
      linear_combination
        (Segre.det (zeroMomentProject zeroMomentConst) (zeroMomentProject (zeroMomentLinear g))
          (zeroMomentProject (zeroMomentSquare g)))*short

theorem center_zero_projected_plane_zero [IsDomain R] [CharZero R] (g u : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u g=0) :
    Segre.det (zeroMomentProject (baseHop g)) (zeroMomentProject (reducedClock g u))
      (zeroMomentProject (rearHead g u))=0 := by
  have h:=center_zero_projected_plane_factor g u clean
  rw [root,mul_zero,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
