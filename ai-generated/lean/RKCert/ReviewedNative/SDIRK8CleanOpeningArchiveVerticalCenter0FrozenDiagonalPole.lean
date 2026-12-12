module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ProjectedHeadReads
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CandidateSideTwoJet
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0EulerThirdScalar
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The diagonal projected slope is the signed (1,3) pole of
the original frozen side. The exact centered relation is used
before reducing the coefficient ring or taking any determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0Sparse (W_center_zero)
open VerticalCenter0Head (zeroE13)
open VerticalCenter0TwoJet SegreProjectedHead
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem side_p_at_X (right : Bool) (u : R) :
    sideLeftP right u=sidePValue right (X:R[X]) (C u) := by
  funext i
  cases right <;> fin_cases i <;>
    simp [sideLeftP,sidePValue,homogeneous3,baseHop,rearHop,a0,a1,a2,map_ofNat]
  all_goals ring

private theorem side_q_at_X (right : Bool) (u : R) :
    sideLeftQ right u=sideQValue right (X:R[X]) (C u) := by
  funext i
  cases right <;> fin_cases i <;>
    simp [sideLeftQ,sideQValue,homogeneous2,reducedClock,rearHead,a0,a1,a2,map_ofNat]
  all_goals ring

private theorem side_front_at_X (right : Bool) (u : R) :
    view (sideLeftP right u) (sideLeftQ right u)=actualSideFront right (X:R[X]) (C u) := by
  rw [side_p_at_X,side_q_at_X,side_front_read]

private def frozenMomentKernel (g u r s : R) : Kernels R :=
  subKernel (scaleKernel r (J g u)) (scaleKernel s (W g u))

private theorem frozen_kernel_map (f : R→+*S) (g u r s : R) :
    mapKernel f (frozenMomentKernel g u r s)=frozenMomentKernel (f g) (f u) (f r) (f s) := by
  funext i j
  have hj : f (J g u i j)=J (f g) (f u) i j := congrFun (congrFun (J_map f g u) i) j
  have hw : f (W g u i j)=W (f g) (f u) i j := congrFun (congrFun (W_map f g u) i) j
  simp only [mapKernel,frozenMomentKernel,subKernel,scaleKernel,map_sub,map_mul,hj,hw]

private theorem frozen_pole_euler (u r s : R) :
    let K:=frozenMomentKernel (X:R[X]) (C u) (C r) (C s)
    let A:=Y (X:R[X]) K VerticalCenter0Sparse.e23
    let B:=Y (X:R[X]) K zeroE13
    X*A.a.derivative=14*A.a-B.a ∧
      X*A.b.derivative=13*A.b-B.b ∧ X*A.c.derivative=14*A.c-B.c := by
  have hj := center_zero_Y_euler_polar (sideLeftP false u) (sideLeftQ false u)
    (homogeneous3_euler _) (homogeneous2_euler _)
  have hw := center_zero_Y_euler_polar (sideLeftP true u) (sideLeftQ true u)
    (homogeneous3_euler _) (homogeneous2_euler _)
  dsimp only at hj hw ⊢
  have left : actualSideFront false (X:R[X]) (C u)=J X (C u) := rfl
  have right : actualSideFront true (X:R[X]) (C u)=W X (C u) := rfl
  rw [side_front_at_X false u,left] at hj
  rw [side_front_at_X true u,right] at hw
  obtain ⟨ha,hb,hc⟩:=hj
  obtain ⟨ia,ib,ic⟩:=hw
  simp only [frozenMomentKernel,Y_sub_left,Y_scale_left,subColumn,scale,derivative_sub,
    derivative_mul,derivative_C,zero_mul,zero_add]
  refine ⟨?_,?_,?_⟩
  · linear_combination C r*ha-C s*ia
  · linear_combination C r*hb-C s*ib
  · linear_combination C r*hc-C s*ic

omit [CommRing R] in
private theorem pole_eq (a b : Segre.Col R) (x : a.a=b.a) (y : a.b=b.b) (z : a.c=b.c) : a=b := by
  cases a
  cases b
  simp_all

/-- Exact signed diagonal relation at a centered frozen side.
No inverse of the center, the pole, or the calibration 16 is used. -/
theorem actual_center_zero_diagonal_projected_pole (a u r s : R)
    (rel : fixedSideProjection a u (0:R) r s=⟨0,0,0⟩) :
    scale a (headCoeff (fixedSideDiagonal a u r s) 1)=
      scale (-16) (Y a (subKernel (scaleKernel r (J a u)) (scaleKernel s (W a u))) zeroE13) := by
  let K:=frozenMomentKernel (X:R[X]) (C u) (C r) (C s)
  let A:=Y (X:R[X]) K VerticalCenter0Sparse.e23
  let B:=Y (X:R[X]) K zeroE13
  let U:=fixedSideProjection (X:R[X]) (C u) 0 (C r) (C s)
  let f: R[X]→+*R[X]:=(taylorAlgHom a).toRingHom
  let e: R[X]→+*R:=evalRingHom a
  have uWire : U=scale (16:R[X]) A := by
    have d := fixed_side_projection_exterior (X:R[X]) (C u) 0 (C r) (C s)
    rw [W_center_zero,Y_scale_right] at d
    change U=scale (-1:R[X]) (scale (-16:R[X]) A) at d
    rw [d]
    simp only [scale,neg_mul,one_mul,neg_neg]
  have fX : f (X:R[X])=X+C a := taylor_X a
  have fC (b : R) : f (C b)=C b := taylor_C a b
  have eX : e (X:R[X])=a := eval_X
  have eC (b : R) : e (C b)=b := eval_C
  have tWire : mapColumn f U=fixedSideDiagonal a u r s := by
    dsimp only [U,fixedSideDiagonal]
    rw [fixed_side_projection_map,fX,map_zero,fC,fC,fC]
  have zero : scale (16:R) (mapColumn e A)=(⟨0,0,0⟩:Segre.Col R) := by
    have d : mapColumn e U=fixedSideProjection a u (0:R) r s := by
      dsimp only [U]
      rw [fixed_side_projection_map,eX,map_zero,eC,eC,eC]
    rw [uWire,scale_map,map_ofNat,rel] at d
    exact d
  have bRead : mapColumn e B=Y a (frozenMomentKernel a u r s) zeroE13 := by
    dsimp only [B,K]
    rw [Y_map,frozen_kernel_map,eX,eC,eC,eC,eval_e13]
  have c16 : C (16:R)=(16:R[X]) := map_ofNat (C : R→+*R[X]) 16
  have pRead : headCoeff (fixedSideDiagonal a u r s) 1=
      scale (16:R) (headCoeff (mapColumn f A) 1) := by
    rw [←tWire,uWire,scale_map,map_ofNat]
    simp only [←c16,headCoeff,scale,coeff_C_mul]
  obtain ⟨ha,hb,hc⟩:=frozen_pole_euler u r s
  have h14 : C (14:R)=(14:R[X]) := map_ofNat (C : R→+*R[X]) 14
  have h13 : C (13:R)=(13:R[X]) := map_ofNat (C : R→+*R[X]) 13
  have aLaw := taylor_euler_shift a 14 A.a B.a 0 (by simpa only [h14] using ha)
  have bLaw := taylor_euler_shift a 13 A.b B.b 0 (by simpa only [h13] using hb)
  have cLaw := taylor_euler_shift a 14 A.c B.c 0 (by simpa only [h14] using hc)
  simp only [Nat.cast_zero,zero_add,mul_one,sub_zero,taylor_coeff_zero] at aLaw bLaw cLaw
  have zA : (16:R)*A.a.eval a=0 := congrArg Segre.Col.a zero
  have zB : (16:R)*A.b.eval a=0 := congrArg Segre.Col.b zero
  have zC : (16:R)*A.c.eval a=0 := congrArg Segre.Col.c zero
  change scale a (headCoeff (fixedSideDiagonal a u r s) 1)=
    scale (-16) (Y a (frozenMomentKernel a u r s) zeroE13)
  rw [pRead,←bRead]
  apply pole_eq
  · change a*(16*(taylor a A.a).coeff 1)= -16*B.a.eval a
    linear_combination 16*aLaw+14*zA
  · change a*(16*(taylor a A.b).coeff 1)= -16*B.b.eval a
    linear_combination 16*bLaw+13*zB
  · change a*(16*(taylor a A.c).coeff 1)= -16*B.c.eval a
    linear_combination 16*cLaw+14*zC

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
