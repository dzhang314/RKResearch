module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPlane
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The sparse e23 right read is a fixed linear transformation of
three projected Plücker entries. The ordered shared-line identity
therefore transports the small signed center-zero plane certificate
to the actual raw R₀ and R₁, without selecting or dividing by a pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns NormalizedTable
open VerticalCenter0Model
open VerticalCenter2Cross (cross cross_scale det_as_cross contractCross)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def zeroMomentWedge (p q : Segre.Col R) : Segre.Col R :=
  ⟨cross p q 0,cross p q 1,cross p q 2⟩

def zeroMomentDot (r p : Segre.Col R) : R := r.a*p.a+r.b*p.b+r.c*p.c

def zeroMomentCalRow (g : R) : Fin 3→Segre.Col R :=
  ![⟨g^2,-g,1⟩,⟨-2*g,1,0⟩,⟨-2*g,1+4*g,-7⟩]

def zeroMomentCalibrate (g : R) (p : Segre.Col R) : Segre.Col R :=
  ⟨zeroMomentDot (zeroMomentCalRow g 0) p,zeroMomentDot (zeroMomentCalRow g 1) p,
    zeroMomentDot (zeroMomentCalRow g 2) p⟩

omit [CommRing R] in
private theorem moment_col_eq (a b : Segre.Col R) (h₀ : a.a=b.a) (h₁ : a.b=b.b) (h₂ : a.c=b.c) :
    a=b := by
  cases a
  cases b
  simp_all

private theorem zero_e23_pair_form (m : Kernels R) (p q : Vectors R) :
    exteriorValue m (view p q) e23=
      dotFour p (fun i=>m i 2)*dotFour q (fun i=>m i 3)-
        dotFour p (fun i=>m i 3)*dotFour q (fun i=>m i 2) := by
  simp [exteriorValue,pairPush,ExteriorPencil.contract,view,wedge,e23,dotFour]
  ring

private theorem zero_add_kernel_dot (m n : Kernels R) (p : Vectors R) (k : Fin 4) :
    dotFour p (fun i=>addKernel m n i k)=dotFour p (fun i=>m i k)+dotFour p (fun i=>n i k) := by
  simp only [dotFour,addKernel]
  ring

private theorem zero_moment_slots (g : R) (p : Vectors R) :
    let P:=zeroMomentProject p
    dotFour p (fun i=>wordBasis g [] i 2)=P.a ∧
      dotFour p (fun i=>wordBasis g [] i 3)=P.b ∧
      dotFour p (fun i=>wordBasis g [none] i 2)=P.b-g*P.a ∧
      dotFour p (fun i=>wordBasis g [none] i 3)=P.c-g*P.b ∧
      dotFour p (fun i=>wordBasis g [some 0] i 2)=P.a-3*P.b ∧
      dotFour p (fun i=>wordBasis g [some 0] i 3)=P.b-4*P.c := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [dotFour,wordBasis,readTerminal,affine,basisMoment,zeroMomentProject,mass,Nat.factorial]
  all_goals ring

/-- The sign and coordinate order are the stock ab, ac, bc order.
No point evaluation or characteristic hypothesis enters. -/
theorem center_zero_e23_calibration (g : R) (p q : Vectors R) :
    Y g (view p q) e23=
      zeroMomentCalibrate g (zeroMomentWedge (zeroMomentProject p) (zeroMomentProject q)) := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩:=zero_moment_slots g p
  obtain ⟨q₀,q₁,q₂,q₃,q₄,q₅⟩:=zero_moment_slots g q
  apply moment_col_eq
  · change exteriorValue (wordBasis g [none]) (view p q) e23=_
    simp only [zero_e23_pair_form,p₂,p₃,q₂,q₃]
    simp [zeroMomentCalibrate,zeroMomentCalRow,zeroMomentDot,zeroMomentWedge,cross]
    ring
  · change exteriorPolar (wordBasis g []) (wordBasis g [none]) (view p q) e23=_
    simp only [exteriorPolar,zero_e23_pair_form,zero_add_kernel_dot,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃]
    simp [zeroMomentCalibrate,zeroMomentCalRow,zeroMomentDot,zeroMomentWedge,cross]
    ring
  · change exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) (view p q) e23=_
    simp only [exteriorPolar,zero_e23_pair_form,zero_add_kernel_dot,p₂,p₃,p₄,p₅,q₂,q₃,q₄,q₅]
    simp [zeroMomentCalibrate,zeroMomentCalRow,zeroMomentDot,zeroMomentWedge,cross]
    ring

private theorem moment_dot_minor (a b x y : Segre.Col R) :
    zeroMomentDot a x*zeroMomentDot b y-zeroMomentDot b x*zeroMomentDot a y=
      cross a b 0*cross x y 0+cross a b 1*cross x y 1+cross a b 2*cross x y 2 := by
  simp [zeroMomentDot,cross]
  ring

private theorem zero_calibrate_cross_zero (g : R) (a b : Segre.Col R)
    (h : ∀j,cross a b j=0) (j : Fin 3) :
    cross (zeroMomentCalibrate g a) (zeroMomentCalibrate g b) j=0 := by
  fin_cases j
  · change zeroMomentDot (zeroMomentCalRow g 0) a * zeroMomentDot (zeroMomentCalRow g 1) b-
      zeroMomentDot (zeroMomentCalRow g 1) a * zeroMomentDot (zeroMomentCalRow g 0) b=0
    rw [moment_dot_minor,h 0,h 1,h 2]
    simp only [mul_zero,add_zero]
  · change zeroMomentDot (zeroMomentCalRow g 0) a * zeroMomentDot (zeroMomentCalRow g 2) b-
      zeroMomentDot (zeroMomentCalRow g 2) a * zeroMomentDot (zeroMomentCalRow g 0) b=0
    rw [moment_dot_minor,h 0,h 1,h 2]
    simp only [mul_zero,add_zero]
  · change zeroMomentDot (zeroMomentCalRow g 1) a * zeroMomentDot (zeroMomentCalRow g 2) b-
      zeroMomentDot (zeroMomentCalRow g 2) a * zeroMomentDot (zeroMomentCalRow g 1) b=0
    rw [moment_dot_minor,h 0,h 1,h 2]
    simp only [mul_zero,add_zero]

/-- No nonzero coordinate of the common line is required. -/
theorem center_zero_shared_projected_wedge (a b h : Segre.Col R) (s t : R) (j : Fin 3) :
    let c:=add (scale s a) (scale t b)
    cross (zeroMomentWedge a b) (zeroMomentWedge c h) j=
      columnEntry c j*Segre.det a b h := by
  fin_cases j <;> simp [zeroMomentWedge,cross,columnEntry,Segre.det,add,scale] <;> ring

private theorem moment_cross_scale_left (k : R) (a b : Segre.Col R) (j : Fin 3) :
    cross (scale k a) b j=k*cross a b j := by
  fin_cases j <;> simp [cross,scale] <;> ring

theorem center_zero_side_cross_zero [IsDomain R] [CharZero R] (g u : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u g=0) (j : Fin 3) :
    cross (zeroSideColumn false g u) (zeroSideColumn true g u) j=0 := by
  let a:=zeroMomentProject (baseHop g)
  let b:=zeroMomentProject (reducedClock g u)
  let h:=zeroMomentProject (rearHead g u)
  let c:=zeroMomentProject (rearHop g u)
  have A : zeroSideColumn false g u=scale 4 (zeroMomentCalibrate g (zeroMomentWedge a b)) := by
    change Y g (scaleKernel (4:R) (view (baseHop g) (reducedClock g u))) e23=_
    rw [Y_scale_left,center_zero_e23_calibration]
  have D : zeroSideColumn true g u=zeroMomentCalibrate g (zeroMomentWedge c h) := by
    change Y g (view (rearHop g u) (rearHead g u)) e23=_
    rw [center_zero_e23_calibration]
  have cl : c=add (scale (4*(u-2)) a) (scale (-(2*g*(3*u-2))) b) :=
    center_zero_projected_hop_line g u clean
  have zero : ∀ l,cross (zeroMomentWedge a b) (zeroMomentWedge c h) l=0 := by
    intro l
    rw [cl,center_zero_shared_projected_wedge]
    have dd : Segre.det a b h=0 := center_zero_projected_plane_zero g u clean root
    rw [dd,mul_zero]
  rw [A,D,moment_cross_scale_left,zero_calibrate_cross_zero g _ _ zero j,mul_zero]

theorem exact_clean_center_zero_raw_R01_zero_on_cubic [IsDomain R] [CharZero R] (g u : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u g=0) :
    archiveRawNormalizedR g u (0:R) 0=0 ∧ archiveRawNormalizedR g u (0:R) 1=0 := by
  let p:=normalized g u (0:R)
  have z (j : Fin 3) : cross (p 2) (p 3) j=0 := by
    change cross (normalized g u (0:R) 2) (normalized g u (0:R) 3) j=0
    rw [normalized_two_zero_scale,normalized_three_zero_scale,cross_scale,center_zero_side_cross_zero g u clean root,mul_zero]
  constructor
  · change Segre.det (p 1) (p 2) (p 3)=0
    rw [det_as_cross]
    simp only [contractCross,z,mul_zero,sub_zero,add_zero]
  · change -Segre.det (p 0) (p 2) (p 3)=0
    rw [det_as_cross]
    simp only [contractCross,z,mul_zero,sub_zero,add_zero,neg_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
