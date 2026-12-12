module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0EulerThreeJet
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEulerThird
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0NegativePoleKernel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateSideTwoJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateSideTwoJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Assemble the three scalar Euler laws on one actual frozen
left side. Only the positive right slots are a physical
exterior deck. The negative slot is an exact moment extension. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0Head (zeroE13)
open VerticalCenter0TwoJet
open VerticalCenter0Sparse (zeroSideColumn)
open IntegralWord
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def centerZeroThirdScale (w a v : R) : R :=
  6+6*w*a*v+3*w*(w+1)*a^2*v^2+w*(w+1)*(w+2)*a^3*v^3

def centerZeroThirdDiag (a v : R) (p : Segre.Col R) : Segre.Col R :=
  ⟨centerZeroThirdScale 14 a v*p.a,centerZeroThirdScale 13 a v*p.b,
    centerZeroThirdScale 14 a v*p.c⟩

private theorem positive_0312 (R : Type*) [CommRing R] :
    (zeroE03PlusE12:Kernels R)=addKernel (positiveRightWedge 0 3) (positiveRightWedge 1 2) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [zeroE03PlusE12,positiveRightWedge,addKernel,view,wedge]

/-- A single side of the actual projected four-jet. The right
W stencil will be combined with this separately; thus this
theorem never evaluates an actual cofactor coefficient. -/
theorem actual_center_zero_side_euler_four_nil (right : Bool) (a u v : R) (nil : v^4=0) :
    let g:=thirdEulerPoint a v
    let K:=if right then W g u else J g u
    let A:=Y g K VerticalCenter0Sparse.e23
    let B:=Y g K zeroE13
    let E:=add (Y g K (positiveRightWedge 0 3)) (Y g K (positiveRightWedge 1 2))
    let F:=add (negativeBoundaryPolar g K) (scale 2 (Y g K (positiveRightWedge 0 2)))
    add (scale 6 A) (add (scale (6*v*g) B) (add (scale (3*v^2*g^2) E) (scale (v^3*g^3) F)))=
      centerZeroThirdDiag a v (zeroSideColumn right a u) := by
  let g:=thirdEulerPoint a v
  let K:=actualSideFront right g u
  let p:=sideLeftP right u
  let q:=sideLeftQ right u
  let A:=Y (X:R[X]) (view p q) VerticalCenter0Sparse.e23
  let B:=Y (X:R[X]) (view p q) zeroE13
  let E:=Y (X:R[X]) (view p q) zeroE03PlusE12
  let F:=thirdRightPolar p q
  have hp : EulerHom 3 p:=homogeneous3_euler _
  have hq : EulerHom 2 q:=homogeneous2_euler _
  obtain ⟨a₁,a₂,a₃⟩:=center_zero_Y_euler_polar p q hp hq
  obtain ⟨b₁,b₂,b₃⟩:=center_zero_Y_euler_polar_second p q hp hq
  obtain ⟨c₁,c₂,c₃⟩:=center_zero_Y_euler_polar_third p q hp hq
  have n14 : C (14:R)=(14:R[X]) := map_ofNat (C : R→+*R[X]) 14
  have n13 : C (13:R)=(13:R[X]) := map_ofNat (C : R→+*R[X]) 13
  have s14 : (14:R[X])-1=13 := by ring
  have s13 : (13:R[X])-1=12 := by ring
  have t14 : (14:R[X])-2=12 := by ring
  have t13 : (13:R[X])-2=11 := by ring
  have J₁:=euler_scalar_third_jet_cleared A.a B.a E.a F.a a 14 v nil
    (by simpa only [n14] using a₁)
    (by simpa only [map_sub,map_one,n14,s14] using b₁)
    (by simpa only [map_sub,map_ofNat,t14] using c₁)
  have J₂:=euler_scalar_third_jet_cleared A.b B.b E.b F.b a 13 v nil
    (by simpa only [n13] using a₂)
    (by simpa only [map_sub,map_one,n13,s13] using b₂)
    (by simpa only [map_sub,map_ofNat,t13] using c₂)
  have J₃:=euler_scalar_third_jet_cleared A.c B.c E.c F.c a 14 v nil
    (by simpa only [n14] using a₃)
    (by simpa only [map_sub,map_one,n14,s14] using b₃)
    (by simpa only [map_sub,map_ofNat,t14] using c₃)
  have readA (x : R) : mapColumn (evalRingHom x) A=
      Y x (actualSideFront right x u) VerticalCenter0Sparse.e23 :=
    read_side_eval right x u _ _ (eval_e23 x)
  have readB : mapColumn (evalRingHom g) B=Y g K zeroE13 :=
    read_side_eval right g u _ _ (eval_e13 g)
  have readE : mapColumn (evalRingHom g) E=
      add (Y g K (positiveRightWedge 0 3)) (Y g K (positiveRightWedge 1 2)) := by
    have e := read_side_eval right g u _ _ (eval_e0312 g)
    rw [positive_0312 R,Y_add_right] at e
    exact e
  have atP : (fun i=>(evalRingHom g) (p i))=sidePValue right g u := funext (side_p_eval right g u)
  have atQ : (fun i=>(evalRingHom g) (q i))=sideQValue right g u := funext (side_q_eval right g u)
  have readPole (j k : ℕ) : mapColumn (evalRingHom g) (shiftedRightPolar (X:R[X]) p q j k)=
      shiftedRightPolar g (sidePValue right g u) (sideQValue right g u) j k := by
    have e:=shifted_right_polar_map (evalRingHom g) (X:R[X]) p q j k
    have gx : (evalRingHom g) (X:R[X])=g := eval_X
    rw [gx,atP,atQ] at e
    exact e
  have limb : Y g K (positiveRightWedge 0 2)=
      shiftedRightPolar g (sidePValue right g u) (sideQValue right g u) 1 3 := by
    have e:=Y_positive_pole_as_shifted g (sidePValue right g u) (sideQValue right g u)
      0 2 (by decide)
    rw [side_front_read] at e
    exact e
  have fadd (x y : Segre.Col R[X]) :
      mapColumn (evalRingHom g) (add x y)=add (mapColumn (evalRingHom g) x) (mapColumn (evalRingHom g) y) := by
    simp only [mapColumn,add,map_add]
  have negRead : negativeBoundaryPolar g K=
      shiftedRightPolar g (sidePValue right g u) (sideQValue right g u) 0 4 :=
    (congrArg (negativeBoundaryPolar g) (side_front_read right g u)).symm.trans
      (negative_boundary_polar_wedge g _ _)
  have readF : mapColumn (evalRingHom g) F=
      add (negativeBoundaryPolar g K) (scale 2 (Y g K (positiveRightWedge 0 2))) := by
    dsimp only [F,thirdRightPolar]
    rw [fadd,scale_map,map_ofNat,readPole,readPole,negRead,limb]
  change add (scale 6 (Y g K VerticalCenter0Sparse.e23)) (add (scale (6*v*g) (Y g K zeroE13))
    (add (scale (3*v^2*g^2) (add (Y g K (positiveRightWedge 0 3)) (Y g K (positiveRightWedge 1 2))))
      (scale (v^3*g^3) (add (negativeBoundaryPolar g K) (scale 2 (Y g K (positiveRightWedge 0 2)))))))=
    centerZeroThirdDiag a v (Y a (actualSideFront right a u) VerticalCenter0Sparse.e23)
  rw [←readA g,←readB,←readE,←readF,←readA a]
  apply side_column_ext
  · simpa only [mapColumn,coe_evalRingHom,add,scale,centerZeroThirdDiag,centerZeroThirdScale,add_assoc] using J₁
  · simpa only [mapColumn,coe_evalRingHom,add,scale,centerZeroThirdDiag,centerZeroThirdScale,add_assoc] using J₂
  · simpa only [mapColumn,coe_evalRingHom,add,scale,centerZeroThirdDiag,centerZeroThirdScale,add_assoc] using J₃

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
