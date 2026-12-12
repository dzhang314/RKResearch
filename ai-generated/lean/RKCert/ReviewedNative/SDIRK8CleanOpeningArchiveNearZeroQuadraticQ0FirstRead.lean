module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticCrossHeads
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the first primitive q0 slot via the exact normalized
signed determinant and the fixed sparse moment columns. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (a2 rearGuard)
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (Y_map mapColumn mapKernel wScale e23)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.PolynomialFourColumnGuard

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_q0_first_read (U V : K[X]) (b s : K) (hb : b^2=3)
    (v0 : V.coeff 0=(3+b)/2) (v1 : V.coeff 1=s)
    (live : rearGuard U*rearGuard V≠0) (wLive : (wScale U*wScale V).coeff 0≠0) :
    (archiveSectionCofactors (X:K[X]) U V 0).coeff 1=
      -(100352:K)*wScale (U.coeff 0)*wScale ((3+b)/2)*
        quadraticCrossFirst (U.coeff 0)*(18*(8-12*((3+b)/2))+8*b*s) := by
  let c : K := (3+b)/2
  let u : K := U.coeff 0
  let w := wScale u
  let z := wScale c
  let d := quadraticCrossFirst u
  let h := 8-12*c
  let k := 8*b*s
  let f := evalRingHom (0:K)
  let q := archiveSectionCofactors (X:K[X]) U V 0
  have cRel : quadraticCrossDiscriminant (V.coeff 0)=0 := by
    rw [v0]
    unfold quadraticCrossDiscriminant
    linear_combination (1/2:K)*hb
  have q0 : q.coeff 0=0 := actual_quadratic_q0_constant_zero_of_guard U V cRel live wLive
  obtain ⟨P,Pu,readP⟩:=quadratic_cross_left_head U
  obtain ⟨Q,Qv,readQ⟩:=quadratic_cross_right_head V b s hb v0 v1
  let A := Y (X:K[X]) (W X U) Q
  let B := Y (X:K[X]) P (W X V)
  let E := Y (X:K[X]) (W X U) (W X V)
  have norm : (X:K[X])^2*q=cofactors (normalized (X:K[X]) U V) 0 :=
    actual_quadratic_cofactors_times_X_sq U V live 0
  have e := quadratic_norm_cofactor_scale (X:K[X]) U V 0
  change Segre.det (Y X (W X U) (quadraticCross X V)) (Y X (quadraticCross X U) (W X V)) E=
    (wScale U*wScale V)*cofactors (normalized (X:K[X]) U V) 0 at e
  rw [Pu,Qv,Y_scale_right,Y_scale_left,←norm] at e
  have main : (wScale U*wScale V)*q=(X:K[X])*Segre.det A B E := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=K)))
    calc
      _=(wScale U*wScale V)*((X:K[X])^2*q) := by ring
      _=Segre.det (scale (X^2) A) (scale X B) E := e.symm
      _=_ := by simp only [Segre.det,scale]; ring
  have coeff := congrArg (fun p : K[X]=>p.coeff 1) main
  rw [mul_coeff_one,coeff_X_mul,q0,mul_zero,add_zero] at coeff
  have eU : f U=u := by simp only [f,u,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  have eV : f V=c := by simpa only [f,c,coe_evalRingHom,←coeff_zero_eq_eval_zero] using v0
  have wz : (wScale U*wScale V).coeff 0=w*z := by
    rw [coeff_zero_eq_eval_zero]
    change f (wScale U*wScale V)=_
    simp only [w,z,wScale,a2,map_mul,map_neg,map_pow,map_sub,map_ofNat,map_one,eU,eV]
  rw [wz,coeff_zero_eq_eval_zero] at coeff
  change (w*z)*q.coeff 1=f (Segre.det A B E) at coeff
  have liveW : w*z≠0 := by rw [←wz]; exact wLive
  have fX : f (X:K[X])=0 := eval_X
  have wU : mapKernel f (W (X:K[X]) U)=scaleKernel w e23 := quadratic_W_head U
  have wV : mapKernel f (W (X:K[X]) V)=scaleKernel z e23 := by
    rw [quadratic_W_head,v0]
  have rP : mapKernel f P=scaleKernel d quadraticCrossE13 := readP
  have rQ : mapKernel f Q=
      subKernel (scaleKernel h (quadraticPairKernel 0 3)) (scaleKernel (-k) quadraticCrossE13) := by
    rw [readQ]
    funext i j
    simp only [h,k,c,addKernel,subKernel,scaleKernel,neg_mul,sub_neg_eq_add]
  have fA : mapColumn f A=
      scale w (subColumn (scale h (Y 0 e23 (quadraticPairKernel 0 3)))
        (scale (-k) (Y 0 e23 quadraticCrossE13))) := by
    dsimp only [A]
    rw [Y_map,fX,wU,rQ,Y_scale_left,Y_sub_right,Y_scale_right,Y_scale_right]
  have fB : mapColumn f B=
      scale d (scale z (Y 0 quadraticCrossE13 e23)) := by
    dsimp only [B]
    rw [Y_map,fX,rP,wV,Y_scale_left,Y_scale_right]
  have fE : mapColumn f E=
      scale w (scale z (Y 0 e23 e23)) := by
    dsimp only [E]
    rw [Y_map,fX,wU,wV,Y_scale_left,Y_scale_right]
  have detMap : f (Segre.det A B E)=Segre.det (mapColumn f A) (mapColumn f B) (mapColumn f E) := by
    simp only [Segre.det,mapColumn,map_add,map_sub,map_mul]
  rw [detMap,fA,fB,fE,quadratic_Y_E23_E03,quadratic_Y_E23_E13,quadratic_Y_E13_E23,quadratic_Y_E23_E23]
    at coeff
  apply mul_left_cancel₀ liveW
  change (w*z)*q.coeff 1=(w*z)* (-(100352:K)*w*z*d*(18*h+k))
  calc
    _=_ := coeff
    _=_ := by simp only [Segre.det,subColumn,scale]; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
