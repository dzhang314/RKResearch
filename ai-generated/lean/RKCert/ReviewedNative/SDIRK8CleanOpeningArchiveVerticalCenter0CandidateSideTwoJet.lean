module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0EulerTwoJet
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearWSecond
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two actual rear-normalized side columns have the same
coordinatewise two-jet transport at the reciprocal candidate.
The front uses the original J/W views and their true degree-3 and
degree-2 coefficient vectors. No front-tap or rear-tap is inverted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.ConstantColumns
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0TwoJet
open VerticalCenter0Sparse (zeroSideColumn)
open VerticalCenter0Head (zeroE13)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private noncomputable def sideLeftP (right : Bool) (u : R) : Vectors R[X] :=
  homogeneous3 (if right then ![-a0 1 u,a0 1 u-a1 1 u,a1 1 u-a2 u,a2 u]
    else ![-4,12,-12,4])

private noncomputable def sideLeftQ (right : Bool) (u : R) : Vectors R[X] :=
  homogeneous2 (if right then ![a0 1 u,a1 1 u,a2 u] else ![u-1,3-2*u,u-2])

private def sidePValue (right : Bool) (g u : R) : Vectors R :=
  if right then rearHop g u else fun i=>4*baseHop g i

private def sideQValue (right : Bool) (g u : R) : Vectors R :=
  if right then rearHead g u else reducedClock g u

private def actualSideFront (right : Bool) (g u : R) : Kernels R :=
  if right then W g u else J g u

private theorem side_p_eval (right : Bool) (g u : R) (i : Fin 4) :
    (sideLeftP right u i).eval g=sidePValue right g u i := by
  cases right <;> fin_cases i <;>
    simp [sideLeftP,sidePValue,homogeneous3,baseHop,rearHop,a0,a1,a2]
  all_goals ring

private theorem side_q_eval (right : Bool) (g u : R) (i : Fin 4) :
    (sideLeftQ right u i).eval g=sideQValue right g u i := by
  cases right <;> fin_cases i <;>
    simp [sideLeftQ,sideQValue,homogeneous2,reducedClock,rearHead,a0,a1,a2]
  all_goals ring

private theorem side_front_read (right : Bool) (g u : R) :
    view (sidePValue right g u) (sideQValue right g u)=actualSideFront right g u := by
  cases right
  · funext i j
    simp [sidePValue,sideQValue,actualSideFront,J,view,wedge,scaleKernel]
    ring
  · rfl

private theorem map_side_front (right : Bool) (g u : R) :
    mapKernel (evalRingHom g) (view (sideLeftP right u) (sideLeftQ right u))=
      actualSideFront right g u := by
  rw [←side_front_read]
  funext i j
  simp only [mapKernel,view,wedge,coe_evalRingHom,eval_sub,eval_mul,side_p_eval,side_q_eval]

private theorem eval_e23 (g : R) :
    mapKernel (evalRingHom g) (VerticalCenter0Sparse.e23 : Kernels R[X])=VerticalCenter0Sparse.e23 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapKernel,VerticalCenter0Sparse.e23,view,wedge]

private theorem eval_e13 (g : R) :
    mapKernel (evalRingHom g) (zeroE13 : Kernels R[X])=zeroE13 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapKernel,zeroE13,view,wedge]

private theorem eval_e0312 (g : R) :
    mapKernel (evalRingHom g) (zeroE03PlusE12 : Kernels R[X])=zeroE03PlusE12 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapKernel,zeroE03PlusE12,addKernel,view,wedge]

private theorem read_side_eval (right : Bool) (g u : R) (k : Kernels R[X]) (l : Kernels R)
    (simple : mapKernel (evalRingHom g) k=l) :
    mapColumn (evalRingHom g) (Y (X:R[X]) (view (sideLeftP right u) (sideLeftQ right u)) k)=
      Y g (actualSideFront right g u) l := by
  have x : (evalRingHom g) (X:R[X])=g := eval_X
  rw [Y_map,x,map_side_front,simple]

omit [CommRing R] in
private theorem side_column_ext (p q : Segre.Col R) (pa : p.a=q.a) (pb : p.b=q.b) (pc : p.c=q.c) :
    p=q := by
  cases p
  cases q
  simp_all

private theorem Y_add_right (g : R) (p q r : Kernels R) :
    Y g p (addKernel q r)=add (Y g p q) (Y g p r) := by
  have e : addKernel q r=subKernel q (scaleKernel (-1:R) r) := by
    funext i j
    simp only [addKernel,subKernel,scaleKernel]
    ring
  rw [e,Y_sub_right,Y_scale_right]
  apply side_column_ext <;> simp [subColumn,add,scale]

private theorem read_center_zero_stencil (g t z : R) (p : Kernels R) :
    Y g p (centerZeroRearStencil t z)=
      add (Y g p VerticalCenter0Sparse.e23) (add (scale t (Y g p zeroE13))
        (scale z (Y g p zeroE03PlusE12))) := by
  rw [centerZeroRearStencil,Y_add_right,Y_add_right,Y_scale_right,Y_scale_right]

def centerZeroScale (w a v half : R) : R := 1+w*a*v+half*w*(w+1)*a^2*v^2

def centerZeroDiagonalTwoJet (a v half : R) (p : Segre.Col R) : Segre.Col R :=
  ⟨centerZeroScale 14 a v half*p.a,centerZeroScale 13 a v half*p.b,
    centerZeroScale 14 a v half*p.c⟩

/-- Actual Y side at the moving reciprocal candidate, still in the
auxiliary cube-zero ring, with original W23 scalar kept. -/
theorem center_zero_candidate_side_two_jet (right : Bool) (a u v half : R)
    (inv : (2:R)*half=1) (nil : v^3=0) :
    let g:=twoJetPoint a v
    Y g (if right then W g u else J g u) (W g v)=
      scale (-((a2 v)^2)) (centerZeroDiagonalTwoJet a v half (zeroSideColumn right a u)) := by
  let g:=twoJetPoint a v
  let p:=sideLeftP right u
  let q:=sideLeftQ right u
  let A:=Y (X:R[X]) (view p q) VerticalCenter0Sparse.e23
  let B:=Y (X:R[X]) (view p q) zeroE13
  let E:=Y (X:R[X]) (view p q) zeroE03PlusE12
  have hp : EulerHom 3 p := homogeneous3_euler _
  have hq : EulerHom 2 q := homogeneous2_euler _
  obtain ⟨aA,aB,aC⟩:=center_zero_Y_euler_polar p q hp hq
  obtain ⟨bA,bB,bC⟩:=center_zero_Y_euler_polar_second p q hp hq
  have C14 : C (14:R)=(14:R[X]) := map_ofNat (C : R→+*R[X]) 14
  have C13 : C (13:R)=(13:R[X]) := map_ofNat (C : R→+*R[X]) 13
  have sub14 : (14:R[X])-1=13 := by ring
  have sub13 : (13:R[X])-1=12 := by ring
  have dA:=euler_scalar_two_jet A.a B.a E.a a 14 half v inv nil
    (by simpa only [C14] using aA) (by simpa only [map_sub,C14,map_one,sub14] using bA)
  have dB:=euler_scalar_two_jet A.b B.b E.b a 13 half v inv nil
    (by simpa only [C13] using aB) (by simpa only [map_sub,C13,map_one,sub13] using bB)
  have dC:=euler_scalar_two_jet A.c B.c E.c a 14 half v inv nil
    (by simpa only [C14] using aC) (by simpa only [map_sub,C14,map_one,sub14] using bC)
  have readA (x : R) : mapColumn (evalRingHom x) A=Y x (actualSideFront right x u) VerticalCenter0Sparse.e23 :=
    read_side_eval right x u _ _ (eval_e23 x)
  have readB : mapColumn (evalRingHom g) B=Y g (actualSideFront right g u) zeroE13 :=
    read_side_eval right g u _ _ (eval_e13 g)
  have readE : mapColumn (evalRingHom g) E=Y g (actualSideFront right g u) zeroE03PlusE12 :=
    read_side_eval right g u _ _ (eval_e0312 g)
  change Y g (actualSideFront right g u) (W g v)=
    scale (-((a2 v)^2)) (centerZeroDiagonalTwoJet a v half
      (Y a (actualSideFront right a u) VerticalCenter0Sparse.e23))
  rw [center_zero_rear_W_cube_zero g v half inv nil,Y_scale_right,read_center_zero_stencil]
  apply congrArg (scale (-((a2 v)^2)))
  rw [←readA g,←readB,←readE,←readA a]
  apply side_column_ext <;>
    simp only [add,scale,mapColumn,coe_evalRingHom,centerZeroDiagonalTwoJet,centerZeroScale]
  · linear_combination dA
  · linear_combination dB
  · linear_combination dC

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
