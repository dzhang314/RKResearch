module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockGateOrder
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockRescale
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockCrossedFace
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticCrossClockGate
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSignedCrossHead
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticCrossHeads
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockConstant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Pay only the fourth diagonal slot of the original clock.
A unit rescale and an exact right shift expose the vanished
column. Its only relevant first coefficient is the skew paid
from the original moment rows. There is no tensor replay. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (e23 wScale mapColumn mapKernel Y_map)
open VerticalCenter2Model (gateOf)
open VerticalHistorical (historicalUnprimitiveGate)
open RKResearch.Certified.PolynomialFourColumnGuard (cofactors shift)
open RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)
open RKResearch.Certified.FiniteBranchSeparation (X_pow_dvd_of_trailing_mul)

section Ring
variable {R : Type*} [CommRing R]

private def doubleShearedResidue (z k : R) : Kernels R :=
  addKernel (scaleKernel z
    (addKernel (scaleKernel k (quadraticPairKernel 0 3)) (scaleKernel (-18*k) quadraticCrossE13)))
    (scaleKernel (126*k) (scaleKernel z e23))

private theorem double_sheared_Y_heads (z k : R) :
    Y (0:R) e23 (doubleShearedResidue z k) = ⟨0,0,0⟩ ∧
    Y (0:R) quadraticCrossE13 (doubleShearedResidue z k) = ⟨0,(-2016)*z*k,0⟩ := by
  simp only [doubleShearedResidue,cross_head_Y_add_right,Y_scale_right,
    quadratic_Y_E23_E03,quadratic_Y_E23_E13,quadratic_Y_E23_E23,
    quadratic_Y_E13_E03,quadratic_Y_E13_E13,quadratic_Y_E13_E23]
  constructor <;> apply cross_head_col_ext <;> simp only [scale,add] <;> ring

private theorem double_clock_shift_right (g s : R) (p q w z : Kernels R) :
    gateOf (cofactors (quadraticCrossGateColumns g p (addKernel q (scaleKernel s z)) w z)) =
      gateOf (cofactors (quadraticCrossGateColumns g p q w z)) := by
  have h : quadraticCrossGateColumns g p (addKernel q (scaleKernel s z)) w z =
      shift 0 (-s) (quadraticCrossGateColumns g p q w z) := by
    funext i
    fin_cases i <;>
      simp [quadraticCrossGateColumns,shift,cross_head_Y_add_right,Y_scale_right,add,scale] <;>
      congr 1 <;> ring
    all_goals simp
  rw [h,gate_shift]

end Ring

variable {K : Type*} [Field K] [CharZero K]

private theorem double_sheared_gate_order (U V : K[X]) (P Q : Kernels K[X])
    (A w z k : K)
    (pHead : mapKernel (evalRingHom (0:K)) P = scaleKernel A quadraticCrossE13)
    (qHead : mapKernel (evalRingHom (0:K)) Q =
      addKernel (scaleKernel k (quadraticPairKernel 0 3)) (scaleKernel (-18*k) quadraticCrossE13))
    (uHead : mapKernel (evalRingHom (0:K)) (W (X:K[X]) U) = scaleKernel w e23)
    (vHead : mapKernel (evalRingHom (0:K)) (W (X:K[X]) V) = scaleKernel z e23) :
    (X:K[X])^2 ∣ gateOf (cofactors (quadraticCrossGateColumns (X:K[X]) P
      (addKernel (scaleKernel (C z) Q) (scaleKernel (C (126*k)) (W X V))) (W X U) (W X V))) := by
  let t : K[X] := X
  let e := evalRingHom (0:K)
  let q := addKernel (scaleKernel (C z) Q) (scaleKernel (C (126*k)) (W t V))
  let p := Y t P q
  let b := scale (-1:K[X]) (Y t (W t U) q)
  let r := scale (-1:K[X]) (Y t P (W t V))
  let c := Y t (W t U) (W t V)
  have et : e t=0 := eval_X
  have eC (x : K) : e (C x)=x := eval_C
  have mq : mapKernel e q=doubleShearedResidue z k := by
    dsimp only [q,doubleShearedResidue]
    rw [cross_face_kernel_add,cross_face_kernel_scale,cross_face_kernel_scale,eC,eC,qHead,vHead]
  obtain ⟨headW,headP⟩ := double_sheared_Y_heads z k
  have hp : mapColumn e p = ⟨0,A*((-2016)*z*k),0⟩ := by
    change mapColumn e (Y t P q)=_
    rw [Y_map,et,pHead,mq,Y_scale_left,headP]
    simp only [scale,mul_zero]
  have hb : mapColumn e b = ⟨0,0,0⟩ := by
    have rd : mapColumn e (Y t (W t U) q) = ⟨0,0,0⟩ := by
      rw [Y_map,et,uHead,mq,Y_scale_left,headW]
      simp only [scale,mul_zero]
    change mapColumn e (scale (-1:K[X]) (Y t (W t U) q))=_
    rw [cross_clock_map_scale,rd]
    simp only [scale,mul_zero]
  have hc : mapColumn e c = ⟨-8*(w*z),-112*(w*z),7*(-8*(w*z))⟩ := by
    change mapColumn e (Y t (W t U) (W t V))=_
    rw [Y_map,et,uHead,vHead,Y_scale_left,Y_scale_right,quadratic_Y_E23_E23]
    apply cross_head_col_ext <;> simp only [scale] <;> ring
  have hm : (Y (0:K) e23 (mapKernel e q)).b=0 := by rw [mq,headW]
  have hs : quadraticDoubleClockSkew (Y (0:K) quadraticCrossE13 (mapKernel e q))=0 := by
    rw [mq,headP]
    simp only [quadraticDoubleClockSkew,mul_zero,sub_zero]
  have bh : t^2 ∣ quadraticDoubleClockSkew b := by
    change t^2 ∣ quadraticDoubleClockSkew (scale (-1:K[X]) (Y t (W t U) q))
    rw [quadratic_double_skew_scale]
    exact dvd_mul_of_dvd_right (quadratic_double_left_clock_skew_order U q hm hs) _
  exact quadratic_double_gate_order_two p b r c _ _ _ hp hb hc bh

private theorem double_clock_tensor_eval (g u v : K[X]) :
    (archiveOppositeS g u).eval v = tensorValue g (u+v) (u*v) SymmetricSource.coefficients := by
  let f := evalRingHom v
  have Xv : f (X:(K[X])[X])=v := eval_X
  have Cv (x : K[X]) : f (C x)=x := eval_C
  have h := FrontClock.map_tensor f (C g) (C u+X) (C u*X) SymmetricSource.coefficients
  rw [map_add,map_mul,Cv,Cv,Xv] at h
  exact h

private theorem double_deflated_heads (U V : K[X]) (P Q : Kernels K[X])
    (pu : quadraticCross (X:K[X]) U = scaleKernel X P)
    (qv : quadraticCross (X:K[X]) V = scaleKernel (X^2) Q) :
    quadraticDeflatedCrossKernel (X:K[X]) U=P ∧
      quadraticDeflatedCrossKernel (X:K[X]) V=scaleKernel X Q := by
  constructor
  · funext i j
    have h := congrFun (congrFun ((quadratic_cross_divided_shape (X:K[X]) U).symm.trans pu) i) j
    change (X:K[X])*quadraticDeflatedCrossKernel X U i j=X*P i j at h
    exact mul_left_cancel₀ X_ne_zero h
  · funext i j
    have h := congrFun (congrFun ((quadratic_cross_divided_shape (X:K[X]) V).symm.trans qv) i) j
    change (X:K[X])*quadraticDeflatedCrossKernel X V i j=X^2*Q i j at h
    apply mul_left_cancel₀ (X_ne_zero (R:=K))
    rw [h,scaleKernel,pow_two,mul_assoc]

theorem actual_quadratic_double_slot_four_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    ((archiveOppositeS (X:K[X]) (C (1+a))).eval (quadraticDoubleSeed b)).coeff 4 = 0 := by
  let t : K[X] := X
  let u : K := 1+a
  let c : K := (3+b)/2
  let d := quadraticDoubleOrdinate b
  let k : K := 8-12*c
  let U : K[X] := C u
  let V := quadraticDoubleSeed b
  let w := wScale u
  let z := wScale c
  let e := evalRingHom (0:K)
  have eu : U.coeff 0=u := coeff_C_zero
  have ev : V.coeff 0=c := by
    simp only [V,quadraticDoubleSeed,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,c]
  have ev₁ : V.coeff 1=d := by
    change (C c + (X:K[X])*C d).coeff 1=d
    simp only [coeff_add,coeff_C_succ,coeff_X_mul,coeff_C_zero,zero_add]
  have hd : 8*b*d = -18*k := by
    dsimp only [d,k,c,quadraticDoubleOrdinate]
    linear_combination (60:K)*hb
  obtain ⟨P,shapeP,p0⟩ := quadratic_cross_left_head U
  obtain ⟨Q,shapeQ,q0⟩ := quadratic_cross_right_head V b d hb ev ev₁
  rw [eu] at p0
  change mapKernel e Q=addKernel (scaleKernel k (quadraticPairKernel 0 3))
    (scaleKernel (8*b*d) quadraticCrossE13) at q0
  rw [hd] at q0
  have w0 : mapKernel e (W t U)=scaleKernel w e23 := by rw [quadratic_W_head,eu]
  have z0 : mapKernel e (W t V)=scaleKernel z e23 := by rw [quadratic_W_head,ev]
  obtain ⟨pdef,qdef⟩ := double_deflated_heads U V P Q shapeP shapeQ
  let q := addKernel (scaleKernel (C z) Q) (scaleKernel (C (126*k)) (W t V))
  let G₀ := gateOf (cofactors (quadraticCrossGateColumns t P Q (W t U) (W t V)))
  let G := gateOf (cofactors (quadraticCrossGateColumns t P q (W t U) (W t V)))
  have order : t^2 ∣ G := double_sheared_gate_order U V P Q (quadraticCrossFirst u) w z k p0 q0 w0 z0
  have shear : G=(C z)^3*G₀ := by
    change gateOf (cofactors (quadraticCrossGateColumns t P
      (addKernel (scaleKernel (C z) Q) (scaleKernel (C (126*k)) (W t V))) (W t U) (W t V)))=_
    rw [double_clock_shift_right,cross_face_gate_scale]
  let S := (archiveOppositeS t U).eval V
  let B := (wScale U*wScale V)^3*((2:K[X])^46*7^4)
  let A := (C z)^3*B
  have stock : B*S=t^3*G₀ := by
    change (wScale U*wScale V)^3*((2:K[X])^46*7^4)*((archiveOppositeS t U).eval V)=_
    rw [mul_assoc,double_clock_tensor_eval]
    change (wScale U*wScale V)^3*historicalUnprimitiveGate t U V=_
    rw [quadratic_deflated_clock_gate t U V (X_ne_zero (R:=K)),pdef,qdef]
    exact cross_face_gate_scale t t P Q (W t U) (W t V)
  have raw : A*S=t^3*G := by
    change (C z)^3*B*S=t^3*G
    rw [shear,mul_assoc,stock]
    ring
  have uRel : u^2-2*u-1=0 := by
    dsimp only [u]
    linear_combination ha
  have cRel : quadraticCrossDiscriminant c=0 := by
    dsimp only [c,quadraticCrossDiscriminant]
    linear_combination ((1:K)/2)*hb
  have u1 : u≠1 := by intro h; rw [h] at uRel; norm_num at uRel
  have u2 : u≠2 := by intro h; rw [h] at uRel; norm_num at uRel
  have c1 : c≠1 := by intro h; rw [h] at cRel; norm_num [quadraticCrossDiscriminant] at cRel
  have c2 : c≠2 := by intro h; rw [h] at cRel; norm_num [quadraticCrossDiscriminant] at cRel
  have wl : w≠0 := cross_clock_w_live u (sub_ne_zero.mpr u1) (sub_ne_zero.mpr u2)
  have zl : z≠0 := cross_clock_w_live c (sub_ne_zero.mpr c1) (sub_ne_zero.mpr c2)
  have eC (x : K) : e (C x)=x := eval_C
  have eV : e V=c := (coeff_zero_eq_eval_zero V).symm.trans ev
  have mw : e (wScale U)=w := by rw [cross_face_w_map,eC]
  have mz : e (wScale V)=z := by rw [cross_face_w_map,eV]
  have live : A.coeff 0≠0 := by
    rw [coeff_zero_eq_eval_zero]
    change e A≠0
    simp only [A,B,map_mul,map_pow,map_ofNat,eC,mw,mz]
    exact mul_ne_zero (pow_ne_zero 3 zl) (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero wl zl))
      (mul_ne_zero (pow_ne_zero 46 (by norm_num)) (pow_ne_zero 4 (by norm_num))))
  have fit : t^5 ∣ A*S := by
    rw [raw,show t^5=t^3*t^2 from pow_add t 3 2]
    exact mul_dvd_mul_left _ order
  have paid := X_pow_dvd_of_trailing_mul A S live 5 fit
  exact X_pow_dvd_iff.mp paid 4 (by decide)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
