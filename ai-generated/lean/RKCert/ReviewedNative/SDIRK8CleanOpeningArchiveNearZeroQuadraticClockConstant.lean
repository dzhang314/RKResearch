module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSignedCrossHead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual stock opposite-opening clock at zero diagonal.
Cancel the diagonal over the polynomial coefficient domain by
the already checked crossed gate before evaluating it at zero.
Cancel the two remaining wScale factors only in the formal
opposite-opening polynomial ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource
open ArchiveQ0 (a2)
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
  (e23 wScale mapKernel mapColumn Y_map W_map W_at_zero)
open VerticalCenter2Model (gateOf)
open VerticalHistorical (historicalUnprimitiveGate)
open RKResearch.Certified.PolynomialFourColumnGuard (cofactors)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R S : Type*} [CommRing R] [CommRing S]

def quadraticClockBaseFactor (u : R) : R :=
  (u-1)^2*(u-2)^2*quadraticCrossDiscriminant u

private theorem cross_clock_map_scale (f : R→+*S) (s : R) (a : Segre.Col R) :
    mapColumn f (scale s a)=scale (f s) (mapColumn f a) := by
  simp only [mapColumn,scale,map_mul]

private theorem cross_clock_map_columns (f : R→+*S) (g : R) (p q w z : Kernels R) :
    (fun i=>mapColumn f (quadraticCrossGateColumns g p q w z i))=
      quadraticCrossGateColumns (f g) (mapKernel f p) (mapKernel f q) (mapKernel f w) (mapKernel f z) := by
  funext i
  fin_cases i <;> simp [quadraticCrossGateColumns,cross_clock_map_scale,Y_map]

private theorem cross_clock_map_gate (f : R→+*S) (p : Fin 4→Segre.Col R) :
    f (gateOf (cofactors p))=gateOf (cofactors (fun i=>mapColumn f (p i))) := by
  simp [gateOf,cofactors,Segre.det,mapColumn,map_mul,map_sub,map_add,map_neg]

private theorem cross_clock_eval_deflated (u : R) :
    mapKernel (evalRingHom (0:R)) (quadraticDeflatedCrossKernel (X:R[X]) (C u))=
      scaleKernel (quadraticCrossFirst u) quadraticCrossE13 := by
  let f:=evalRingHom (0:R)
  have first : f (quadraticCrossFirst (C u:R[X]))=quadraticCrossFirst u := by
    simp only [quadraticCrossFirst,quadraticCrossDiscriminant,map_mul,map_add,map_sub,
      map_pow,map_one,map_ofNat,f,coe_evalRingHom,eval_C]
  have e13 : mapKernel f (quadraticCrossE13 : Kernels R[X])=quadraticCrossE13 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mapKernel,quadraticCrossE13]
  funext i j
  have entry := congrFun (congrFun e13 i) j
  change f ((quadraticCrossE13 : Kernels R[X]) i j)=(quadraticCrossE13 : Kernels R) i j at entry
  change f (X*quadraticCrossSecond (X:R[X]) (C u) i j+
      quadraticCrossFirst (C u)*quadraticCrossE13 i j)=
    quadraticCrossFirst u*quadraticCrossE13 i j
  have x0 : f (X:R[X])=0 := eval_X
  simp only [map_add,map_mul,x0,zero_mul,zero_add,first,entry]

private theorem cross_clock_eval_W (u : R) :
    mapKernel (evalRingHom (0:R)) (W (X:R[X]) (C u))=scaleKernel (wScale u) e23 := by
  rw [W_map]
  simp only [coe_evalRingHom,eval_X,eval_C,W_at_zero]

private theorem cross_clock_eval_wScale (u : R) :
    evalRingHom (0:R) (wScale (C u:R[X]))=wScale u := by
  simp only [wScale,a2,map_neg,map_pow,map_mul,map_sub,map_one,map_ofNat,coe_evalRingHom,eval_C]

private theorem cross_clock_eval_unprimitive (u v : R) :
    evalRingHom (0:R) (historicalUnprimitiveGate (X:R[X]) (C u) (C v))=
      historicalUnprimitiveGate (0:R) u v := by
  simp only [historicalUnprimitiveGate,map_mul,map_pow,map_ofNat,FrontClock.map_tensor,map_add,
    coe_evalRingHom,eval_X,eval_C]

private theorem cross_clock_unprimitive_head [IsDomain R] (u v : R)
    (wLive : wScale u*wScale v≠0) :
    historicalUnprimitiveGate (0:R) u v=
      (2:R)^22*7^4*13*(quadraticCrossFirst u*quadraticCrossFirst v)^3 := by
  let f:=evalRingHom (0:R)
  let p:=quadraticCrossGateColumns (X:R[X])
    (quadraticDeflatedCrossKernel X (C u)) (quadraticDeflatedCrossKernel X (C v))
    (W X (C u)) (W X (C v))
  have h := congrArg f (quadratic_deflated_clock_gate (X:R[X]) (C u) (C v) X_ne_zero)
  change f ((wScale (C u)*wScale (C v))^3*historicalUnprimitiveGate (X:R[X]) (C u) (C v))=
    f (gateOf (cofactors p)) at h
  have left : f ((wScale (C u)*wScale (C v))^3*historicalUnprimitiveGate (X:R[X]) (C u) (C v))=
      (wScale u*wScale v)^3*historicalUnprimitiveGate (0:R) u v := by
    simp only [f,map_mul,map_pow,cross_clock_eval_wScale,cross_clock_eval_unprimitive]
  have right : f (gateOf (cofactors p))=
      (2:R)^22*7^4*13*(quadraticCrossFirst u*quadraticCrossFirst v*wScale u*wScale v)^3 := by
    have bank : (fun i=>mapColumn f (p i))=
        quadraticCrossGateColumns (0:R)
          (scaleKernel (quadraticCrossFirst u) quadraticCrossE13)
          (scaleKernel (quadraticCrossFirst v) quadraticCrossE13)
          (scaleKernel (wScale u) e23) (scaleKernel (wScale v) e23) := by
      dsimp only [p,f]
      rw [cross_clock_map_columns]
      simp only [coe_evalRingHom,eval_X,cross_clock_eval_deflated,cross_clock_eval_W]
    rw [cross_clock_map_gate,bank,quadratic_signed_cross_head_pure]
  rw [left,right] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 wLive)
  calc
    _=_ := h
    _=_ := by ring

theorem quadratic_tensor_head_at_zero_of_w_live [IsDomain R] [CharZero R] (u v : R)
    (wLive : wScale u*wScale v≠0) :
    tensorValue (0:R) (u+v) (u*v) SymmetricSource.coefficients=
      13*(quadraticClockBaseFactor u*quadraticClockBaseFactor v)^3 := by
  have factor (x : R) : quadraticCrossFirst x=16*quadraticClockBaseFactor x := by
    unfold quadraticCrossFirst quadraticClockBaseFactor
    ring
  have nz : (2:R)^46*7^4≠0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ nz
  calc
    _=historicalUnprimitiveGate (0:R) u v := rfl
    _=(2:R)^22*7^4*13*(quadraticCrossFirst u*quadraticCrossFirst v)^3 :=
      cross_clock_unprimitive_head u v wLive
    _=_ := by rw [factor,factor]; ring

private theorem cross_clock_w_live [IsDomain R] [CharZero R] (x : R)
    (h1 : x-1≠0) (h2 : x-2≠0) : wScale x≠0 := by
  unfold wScale a2
  exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ h1)) h2))

theorem archive_opposite_S_zero_symbolic [IsDomain R] [CharZero R] (u : R)
    (u1 : u≠1) (u2 : u≠2) :
    archiveOppositeS (0:R) u=
      13*(C (quadraticClockBaseFactor u)*quadraticClockBaseFactor (X:R[X]))^3 := by
  have cu1 : (C u:R[X])-1≠0 := by
    simpa only [map_sub,map_one] using C_ne_zero.mpr (sub_ne_zero.mpr u1)
  have cu2 : (C u:R[X])-2≠0 := by
    simpa only [map_sub,map_ofNat] using C_ne_zero.mpr (sub_ne_zero.mpr u2)
  have x1 : (X:R[X])-1≠0 := by simpa only [C_1] using X_sub_C_ne_zero (1:R)
  have x2 : (X:R[X])-2≠0 := by simpa only [C_ofNat] using X_sub_C_ne_zero (2:R)
  have live : wScale (C u:R[X])*wScale (X:R[X])≠0 :=
    mul_ne_zero (cross_clock_w_live _ cu1 cu2) (cross_clock_w_live _ x1 x2)
  have cbase : C (quadraticClockBaseFactor u)=quadraticClockBaseFactor (C u) := by
    simp only [quadraticClockBaseFactor,quadraticCrossDiscriminant,map_mul,map_sub,map_add,
      map_pow,map_one,map_ofNat]
  change tensorValue (C (0:R)) (C u+X) (C u*X) SymmetricSource.coefficients=_
  rw [map_zero,cbase]
  exact quadratic_tensor_head_at_zero_of_w_live (C u) (X:R[X]) live

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
