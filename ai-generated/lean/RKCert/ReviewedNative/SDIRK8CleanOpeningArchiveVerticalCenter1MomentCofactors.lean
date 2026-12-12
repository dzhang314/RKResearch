module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MomentPlane
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SparseRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentCofactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The sparse e12 rear kernel transports the exact center-one plane
identity to the actual signed cofactors at V=1. No coordinate pivot,
residue polynomial, or actual-lift premise is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Sparse (zeroMomentWedge zeroMomentDot center_zero_shared_projected_wedge)
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter2Cross (cross cross_scale det_as_cross contractCross)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def oneMomentCalRow (g : R) : Fin 3→Segre.Col R :=
  ![⟨g^2,-g,1⟩,⟨-2*g,1,0⟩,⟨-2*g,1+3*g,-5⟩]

def oneMomentCalibrate (g : R) (p : Segre.Col R) : Segre.Col R :=
  ⟨zeroMomentDot (oneMomentCalRow g 0) p,zeroMomentDot (oneMomentCalRow g 1) p,
    zeroMomentDot (oneMomentCalRow g 2) p⟩

omit [CommRing R] in
private theorem moment_col_eq (a b : Segre.Col R) (ha : a.a=b.a) (hb : a.b=b.b) (hc : a.c=b.c) :
    a=b := by
  cases a
  cases b
  simp_all

private theorem one_e12_pair_form (m : Kernels R) (p q : Vectors R) :
    exteriorValue m (view p q) e12=
      dotFour p (fun i=>m i 1)*dotFour q (fun i=>m i 2)-
        dotFour p (fun i=>m i 2)*dotFour q (fun i=>m i 1) := by
  simp [exteriorValue,pairPush,ExteriorPencil.contract,view,wedge,e12,dotFour]
  ring

private theorem one_add_kernel_dot (m n : Kernels R) (p : Vectors R) (k : Fin 4) :
    dotFour p (fun i=>addKernel m n i k)=dotFour p (fun i=>m i k)+dotFour p (fun i=>n i k) := by
  simp only [dotFour,addKernel]
  ring

private theorem one_moment_slots (g : R) (p : Vectors R) :
    let P:=oneMomentProject p
    dotFour p (fun i=>wordBasis g [] i 1)=P.a ∧
      dotFour p (fun i=>wordBasis g [] i 2)=P.b ∧
      dotFour p (fun i=>wordBasis g [none] i 1)=P.b-g*P.a ∧
      dotFour p (fun i=>wordBasis g [none] i 2)=P.c-g*P.b ∧
      dotFour p (fun i=>wordBasis g [some 0] i 1)=P.a-2*P.b ∧
      dotFour p (fun i=>wordBasis g [some 0] i 2)=P.b-3*P.c := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [dotFour,wordBasis,readTerminal,affine,basisMoment,oneMomentProject,mass,Nat.factorial]
  all_goals ring

/-- The polar coordinates use the stock order ab, ac, bc. -/
theorem center_one_e12_calibration (g : R) (p q : Vectors R) :
    Y g (view p q) e12=
      oneMomentCalibrate g (zeroMomentWedge (oneMomentProject p) (oneMomentProject q)) := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩:=one_moment_slots g p
  obtain ⟨q₀,q₁,q₂,q₃,q₄,q₅⟩:=one_moment_slots g q
  apply moment_col_eq
  · change exteriorValue (wordBasis g [none]) (view p q) e12=_
    simp only [one_e12_pair_form,p₂,p₃,q₂,q₃]
    simp [oneMomentCalibrate,oneMomentCalRow,zeroMomentDot,zeroMomentWedge,cross]
    ring
  · change exteriorPolar (wordBasis g []) (wordBasis g [none]) (view p q) e12=_
    simp only [exteriorPolar,one_e12_pair_form,one_add_kernel_dot,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃]
    simp [oneMomentCalibrate,oneMomentCalRow,zeroMomentDot,zeroMomentWedge,cross]
    ring
  · change exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) (view p q) e12=_
    simp only [exteriorPolar,one_e12_pair_form,one_add_kernel_dot,p₂,p₃,p₄,p₅,q₂,q₃,q₄,q₅]
    simp [oneMomentCalibrate,oneMomentCalRow,zeroMomentDot,zeroMomentWedge,cross]
    ring

private theorem moment_dot_minor (a b x y : Segre.Col R) :
    zeroMomentDot a x*zeroMomentDot b y-zeroMomentDot b x*zeroMomentDot a y=
      cross a b 0*cross x y 0+cross a b 1*cross x y 1+cross a b 2*cross x y 2 := by
  simp [zeroMomentDot,cross]
  ring

private theorem one_calibrate_cross_zero (g : R) (a b : Segre.Col R)
    (h : ∀j,cross a b j=0) (j : Fin 3) :
    cross (oneMomentCalibrate g a) (oneMomentCalibrate g b) j=0 := by
  fin_cases j
  · change zeroMomentDot (oneMomentCalRow g 0) a * zeroMomentDot (oneMomentCalRow g 1) b-
      zeroMomentDot (oneMomentCalRow g 1) a * zeroMomentDot (oneMomentCalRow g 0) b=0
    rw [moment_dot_minor,h 0,h 1,h 2]
    simp only [mul_zero,add_zero]
  · change zeroMomentDot (oneMomentCalRow g 0) a * zeroMomentDot (oneMomentCalRow g 2) b-
      zeroMomentDot (oneMomentCalRow g 2) a * zeroMomentDot (oneMomentCalRow g 0) b=0
    rw [moment_dot_minor,h 0,h 1,h 2]
    simp only [mul_zero,add_zero]
  · change zeroMomentDot (oneMomentCalRow g 1) a * zeroMomentDot (oneMomentCalRow g 2) b-
      zeroMomentDot (oneMomentCalRow g 2) a * zeroMomentDot (oneMomentCalRow g 1) b=0
    rw [moment_dot_minor,h 0,h 1,h 2]
    simp only [mul_zero,add_zero]

private theorem moment_cross_scale_left (s : R) (a b : Segre.Col R) (j : Fin 3) :
    cross (scale s a) b j=s*cross a b j := by
  fin_cases j <;> simp [cross,scale] <;> ring

theorem center_one_side_cross_zero [IsDomain R] [CharZero R] (g u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u g=0) (j : Fin 3) :
    cross (Y g (J g u) e12) (Y g (W g u) e12) j=0 := by
  let a:=oneMomentProject (baseHop g)
  let b:=oneMomentProject (reducedClock g u)
  let h:=oneMomentProject (rearHead g u)
  let c:=oneMomentProject (rearHop g u)
  have A : Y g (J g u) e12=scale 4 (oneMomentCalibrate g (zeroMomentWedge a b)) := by
    change Y g (scaleKernel (4:R) (view (baseHop g) (reducedClock g u))) e12=_
    rw [Y_scale_left,center_one_e12_calibration]
  have D : Y g (W g u) e12=oneMomentCalibrate g (zeroMomentWedge c h) := by
    change Y g (view (rearHop g u) (rearHead g u)) e12=_
    rw [center_one_e12_calibration]
  have cl : c=add (scale (4*(u-2)) a) (scale (-(2*g*(3*u-2))) b) :=
    center_one_projected_hop_line g u clean
  have zero : ∀ l,cross (zeroMomentWedge a b) (zeroMomentWedge c h) l=0 := by
    intro l
    rw [cl,center_zero_shared_projected_wedge]
    have dd : Segre.det a b h=0 := center_one_projected_plane_zero g u clean root
    rw [dd,mul_zero]
  rw [A,D,moment_cross_scale_left,one_calibrate_cross_zero g _ _ zero j,mul_zero]

private theorem twice_scale (s t : R) (p : Segre.Col R) :
    scale s (scale t p)=scale (s*t) p := by
  cases p
  simp [scale,mul_assoc]

theorem normalized_two_one_scale (g u : R) :
    normalized g u (1:R) 2=scale (4*g^2) (Y g (J g u) e12) := by
  change scale (-1) (Y g (J g u) (W g (1:R)))=_
  rw [W_center_one,Y_scale_right,twice_scale]
  congr 1
  ring

theorem normalized_three_one_scale (g u : R) :
    normalized g u (1:R) 3=scale (-(4:R)*g^2) (Y g (W g u) e12) := by
  change Y g (W g u) (W g (1:R))=_
  rw [W_center_one,Y_scale_right]

theorem center_one_normalized_wedge_scale (g u : R) (j : Fin 3) :
    cross (normalized g u (1:R) 2) (normalized g u (1:R) 3) j=
      (-(16:R)*g^4)*cross (Y g (J g u) e12) (Y g (W g u) e12) j := by
  rw [normalized_two_one_scale,normalized_three_one_scale,cross_scale]
  ring

theorem exact_clean_center_one_raw_R01_zero_on_cubic [IsDomain R] [CharZero R] (g u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u g=0) :
    archiveRawNormalizedR g u (1:R) 0=0 ∧ archiveRawNormalizedR g u (1:R) 1=0 := by
  let p:=normalized g u (1:R)
  have z (j : Fin 3) : cross (p 2) (p 3) j=0 := by
    change cross (normalized g u (1:R) 2) (normalized g u (1:R) 3) j=0
    rw [center_one_normalized_wedge_scale,center_one_side_cross_zero g u clean root,mul_zero]
  constructor
  · change Segre.det (p 1) (p 2) (p 3)=0
    rw [det_as_cross]
    simp only [contractCross,z,mul_zero,sub_zero,add_zero]
  · change -Segre.det (p 0) (p 2) (p 3)=0
    rw [det_as_cross]
    simp only [contractCross,z,mul_zero,sub_zero,add_zero,neg_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
