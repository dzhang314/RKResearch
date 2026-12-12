module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualFixedThirdGap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0QuarticJetRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FrozenDiagonalPole
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The signed G3 coefficient is read through the formal quartic
quotient. The centered relation is canceled in the lifted domain
before it is transported to a ring with nilpotents. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter0Head (zeroE13)
open VerticalCenter0Sparse (W_center_zero)
open VerticalCenter0TwoJet SegreProjectedHead
open Moment
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem map_positive_pole (f : R→+*S) (j k : Fin 4) :
    mapKernel f (positiveRightWedge j k)=positiveRightWedge j k := by
  funext i l
  have bit (p : Prop) [Decidable p] :
      f (if p then (1:R) else 0)=(if p then (1:S) else 0) := by
    by_cases e : p <;> simp [e]
  simp only [mapKernel,positiveRightWedge,view,wedge,map_sub,map_mul,bit]

private theorem map_pole13 (f : R→+*S) :
    mapKernel f (zeroE13:Kernels R)=zeroE13 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mapKernel,zeroE13,view,wedge]
private theorem map_pole23 (f : R→+*S) :
    mapKernel f (VerticalCenter0Sparse.e23:Kernels R)=VerticalCenter0Sparse.e23 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mapKernel,VerticalCenter0Sparse.e23,view,wedge]

private theorem frozen_third_gap_map (f : R→+*S) (g u r s : R) :
    mapColumn f (actualFixedThirdGap g u r s)=actualFixedThirdGap (f g) (f u) (f r) (f s) := by
  have kv : mapKernel f (frozenMomentKernel g u r s)=frozenMomentKernel (f g) (f u) (f r) (f s) :=
    frozen_kernel_map f g u r s
  let K:=frozenMomentKernel g u r s
  let K':=frozenMomentKernel (f g) (f u) (f r) (f s)
  change mapColumn f (centerZeroThirdGap g (Y g K zeroE13) (Y g K (positiveRightWedge 0 3))
    (Y g K (positiveRightWedge 1 2)) (Y g K (positiveRightWedge 0 2)) (negativeBoundaryPolar g K))=
    centerZeroThirdGap (f g) (Y (f g) K' zeroE13) (Y (f g) K' (positiveRightWedge 0 3))
      (Y (f g) K' (positiveRightWedge 1 2)) (Y (f g) K' (positiveRightWedge 0 2))
      (negativeBoundaryPolar (f g) K')
  have addMap (x y : Segre.Col R) : mapColumn f (add x y)=add (mapColumn f x) (mapColumn f y) := by
    simp only [mapColumn,add,map_add]
  have subMap (x y : Segre.Col R) : mapColumn f (subColumn x y)=subColumn (mapColumn f x) (mapColumn f y) := by
    simp only [mapColumn,subColumn,map_sub]
  simp only [centerZeroThirdGap,centerZeroThirdDirection,addMap,subMap,scale_map,Y_map,
    negative_boundary_polar_map,map_pole13,map_positive_pole,show mapKernel f K=K' from kv,
    map_mul,map_neg,map_pow,map_ofNat]

private theorem exact_center_pole_zero [IsDomain R] [CharZero R] (a u r s : R)
    (rel : fixedSideProjection a u (0:R) r s=⟨0,0,0⟩) :
    Y a (frozenMomentKernel a u r s) VerticalCenter0Sparse.e23=⟨0,0,0⟩ := by
  let w:=Y a (frozenMomentKernel a u r s) VerticalCenter0Sparse.e23
  have e:=fixed_side_projection_exterior a u (0:R) r s
  rw [W_center_zero,Y_scale_right,scale_scale] at e
  change fixedSideProjection a u (0:R) r s=scale ((-1:R)*(-16)) w at e
  have h : scale (16:R) w=(⟨0,0,0⟩:Segre.Col R) := by
    rw [←rel,e]
    have k : (-1:R)*(-16)=16 := by ring
    rw [k]
  have nz16 : (16:R)≠0 := by norm_num
  apply pole_eq
  · exact (mul_eq_zero.mp (congrArg Segre.Col.a h)).resolve_left nz16
  · exact (mul_eq_zero.mp (congrArg Segre.Col.b h)).resolve_left nz16
  · exact (mul_eq_zero.mp (congrArg Segre.Col.c h)).resolve_left nz16

/-- Native third-head coefficient at the formal G3 path, still
over the lifted coefficient ring. No evaluation of the literal
cubic model and no unit is included. -/
theorem actual_center_zero_fixed_third_head [IsDomain R] [CharZero R] (a u r s : R)
    (rel : fixedSideProjection a u (0:R) r s=⟨0,0,0⟩) :
    let G:=thirdEulerPoint (C a) (X:R[X])
    scale 12 (headCoeff (fixedSideProjection G (C u) X (C r) (C s)) 3)=
      scale 16 (actualFixedThirdGap a u r s) := by
  let G:=thirdEulerPoint (C a) (X:R[X])
  let P:=fixedSideProjection G (C u) (X:R[X]) (C r) (C s)
  let Q:=scale ((a2 (X:R[X]))^2) (actualFixedThirdGap G (C u) (C r) (C s))
  let f:=jetMap (X:R[X]) 4
  let m:=f.comp (C:R→+*R[X])
  let v:=f (X:R[X])
  have vnil : v^4=0 := jet_power_zero (X:R[X]) 4
  have Gm : f G=thirdEulerPoint (m a) v := by
    simp only [G,v,m,RingHom.comp_apply,thirdEulerPoint,twoJetPoint,map_add,map_mul,map_pow]
  have fm0 : Y (m a) (frozenMomentKernel (m a) (m u) (m r) (m s))
      VerticalCenter0Sparse.e23=⟨0,0,0⟩ := by
    have e:=congrArg (mapColumn m) (exact_center_pole_zero a u r s rel)
    rw [Y_map,frozen_kernel_map,map_pole23] at e
    simpa only [mapColumn,map_zero] using e
  have mP : mapColumn f P=fixedSideProjection (f G) (m u) v (m r) (m s) := by
    dsimp only [P]
    exact fixed_side_projection_map f G (C u) X (C r) (C s)
  have h12 : f (C (12:R))=(12:JetRing (X:R[X]) 4) := map_ofNat m 12
  have ppow : mapColumn f (scale (C (12:R)) P)=mapColumn f (scale ((X:R[X])^3) Q) := calc
    _=scale 12 (fixedSideProjection (f G) (m u) v (m r) (m s)) := by rw [scale_map,h12,mP]
    _=scale ((a2 v)^2*v^3) (actualFixedThirdGap (f G) (m u) (m r) (m s)) := by
      rw [Gm]
      exact actual_center_zero_fixed_third_gap_nil (m a) (m u) v (m r) (m s) vnil fm0
    _=_ := by
      simp only [Q,scale_map,frozen_third_gap_map,scale_scale]
      let d:=actualFixedThirdGap (f G) (m u) (m r) (m s)
      change scale ((a2 v)^2*v^3) d=scale (v^3*(a2 v)^2) d
      rw [mul_comm ((a2 v)^2) (v^3)]
  have h := headCoeff_from_quartic_jet (scale (C (12:R)) P) Q ppow
  rw [headCoeff_scale_const,headCoeff_zero_eq_column_eval] at h
  let ev : R[X]→+*R:=evalRingHom 0
  have eG : ev G=a := by simp [ev,G,thirdEulerPoint,twoJetPoint]
  have eC (b : R) : ev (C b)=b := eval_C
  have ea2 : ev ((a2 (X:R[X]))^2)=(16:R) := by
    simp only [ev,coe_evalRingHom,a2,eval_pow,eval_mul,eval_ofNat,eval_sub,eval_X,eval_one]
    ring
  change scale (12:R) (headCoeff P 3)=mapColumn ev Q at h
  simpa only [Q,scale_map,ea2,frozen_third_gap_map,eG,eC] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
