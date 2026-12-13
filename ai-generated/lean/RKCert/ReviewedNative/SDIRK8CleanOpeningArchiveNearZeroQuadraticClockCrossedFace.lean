module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockFaceRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticLiteralFaceSimple
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSignedCrossHead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockConstant
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal first quadratic clock chart has a cubic leading face.
Use the right crossed kernel to pay the exact diagonal factor before
reading the two surviving exterior directions. No tensor coefficients
or positive slots of a clock jet are evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource
open ArchiveQ0 (a0 a1 a2 wedge)
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel view)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (e23 wScale jScale mapKernel W_map W_at_zero)
open VerticalCenter2Model (gateOf)
open VerticalHistorical (historicalUnprimitiveGate)
open RKResearch.Certified.PolynomialFourColumnGuard
  (cofactors guardColumns guardCofactors cofactors_guard_columns)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

section Crossed
variable {R S : Type*} [CommRing R] [CommRing S]

private def quadratic_cross_face_right (t c y : R) : Kernels R :=
  let v:=c+t*y
  addKernel (quadraticCrossSecond t v)
    (scaleKernel (16*(v-1)^2*(v-2)^2*((4*c-6)*y+2*t*y^2)) quadraticCrossE13)

private theorem cross_face_right_factor (t c y : R) (hc : quadraticCrossDiscriminant c=0) :
    quadraticDeflatedCrossKernel t (c+t*y)=scaleKernel t (quadratic_cross_face_right t c y) := by
  have d : quadraticCrossDiscriminant (c+t*y)=t*((4*c-6)*y+2*t*y^2) := by
    unfold quadraticCrossDiscriminant at hc ⊢
    linear_combination hc
  funext i j
  simp only [quadraticDeflatedCrossKernel,quadratic_cross_face_right,quadraticCrossFirst,
    addKernel,scaleKernel,d]
  ring

private theorem cross_face_gate_scale (g s : R) (p q w z : Kernels R) :
    gateOf (cofactors (quadraticCrossGateColumns g p (scaleKernel s q) w z))=
      s^3*gateOf (cofactors (quadraticCrossGateColumns g p q w z)) := by
  have h : quadraticCrossGateColumns g p (scaleKernel s q) w z=
      guardColumns 1 1 s (quadraticCrossGateColumns g p q w z) := by
    funext i
    fin_cases i <;> simp [quadraticCrossGateColumns,guardColumns,Y_scale_right,scale]
    all_goals congr 1 <;> ring
    all_goals simp
  rw [h,cofactors_guard_columns]
  simp [gateOf,guardCofactors]
  ring

private theorem cross_face_chart_tensor (g u : R) (v : R[X]) :
    (archiveOppositeS g u).comp v=
      tensorValue (C g) (C u+v) (C u*v) SymmetricSource.coefficients := by
  let f:=compRingHom v
  have c (x : R) : f (C x)=C x := by simp only [f,coe_compRingHom_apply,C_comp]
  have x : f X=v := by simp only [f,coe_compRingHom_apply,X_comp]
  have h:=FrontClock.map_tensor f (C g) (C u+X) (C u*X) SymmetricSource.coefficients
  rw [map_add,map_mul,c g,c u,x] at h
  exact h

private theorem cross_face_kernel_add (f : R→+*S) (p q : Kernels R) :
    mapKernel f (addKernel p q)=addKernel (mapKernel f p) (mapKernel f q) := by
  funext i j
  exact map_add f (p i j) (q i j)

private theorem cross_face_kernel_scale (f : R→+*S) (a : R) (p : Kernels R) :
    mapKernel f (scaleKernel a p)=scaleKernel (f a) (mapKernel f p) := by
  funext i j
  exact map_mul f a (p i j)

private theorem cross_face_pair_map (f : R→+*S) (i j : Fin 4) :
    mapKernel f (quadraticPairKernel i j)=quadraticPairKernel i j := by
  have slot (k l : Fin 4) : f (quadraticUnitVector k l)=quadraticUnitVector k l := by
    unfold quadraticUnitVector
    split <;> simp
  funext k l
  simp only [mapKernel,quadraticPairKernel,view,wedge,map_sub,map_mul,slot]

private theorem cross_face_E13_map (f : R→+*S) :
    mapKernel f (quadraticCrossE13 : Kernels R)=quadraticCrossE13 := by
  rw [←quadratic_pair_kernel_E13 (R:=R),←quadratic_pair_kernel_E13 (R:=S),cross_face_pair_map]

private theorem cross_face_first_map (f : R→+*S) (u : R) :
    f (quadraticCrossFirst u)=quadraticCrossFirst (f u) := by
  simp only [quadraticCrossFirst,quadraticCrossDiscriminant,map_mul,map_sub,map_add,
    map_pow,map_one,map_ofNat]

private theorem cross_face_second_map (f : R→+*S) (g v : R) :
    mapKernel f (quadraticCrossSecond g v)=quadraticCrossSecond (f g) (f v) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapKernel,quadraticCrossSecond,a0,a1,a2,wScale,jScale,map_ofNat]

private theorem cross_face_w_map (f : R→+*S) (v : R) : f (wScale v)=wScale (f v) := by
  simp only [wScale,a2,map_neg,map_pow,map_mul,map_sub,map_one,map_ofNat]

private theorem cross_face_left_read (f : R→+*S) (t u : R) (zero : f t=0) :
    mapKernel f (quadraticDeflatedCrossKernel t u)=
      scaleKernel (quadraticCrossFirst (f u)) quadraticCrossE13 := by
  rw [quadraticDeflatedCrossKernel,cross_face_kernel_add,cross_face_kernel_scale,
    cross_face_kernel_scale,cross_face_first_map,cross_face_E13_map,zero]
  funext i j
  simp only [addKernel,scaleKernel,zero_mul,zero_add]

private theorem cross_face_right_read (f : R→+*S) (t c y : R) (zero : f t=0) :
    mapKernel f (quadratic_cross_face_right t c y)=
      addKernel (quadraticCrossSecond 0 (f c))
        (scaleKernel ((16*(f c-1)^2*(f c-2)^2*(4*f c-6))*f y) quadraticCrossE13) := by
  simp only [quadratic_cross_face_right,cross_face_kernel_add,cross_face_kernel_scale,
    cross_face_second_map,cross_face_E13_map,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
    zero,zero_mul,mul_zero,zero_add,add_zero,mul_assoc]

private theorem cross_face_second_sparse (c k : R)
    (slot03 : wScale c*(-4*(c-1))+jScale c*a0 1 c*a2 c=k)
    (slot12 : wScale c*(-12*(c-1))-jScale c*(a0 1 c*a2 c-(a1 1 c)^2)=0) :
    quadraticCrossSecond 0 c=scaleKernel k (quadraticPairKernel 0 3) := by
  simp only [quadraticCrossSecond]
  rw [slot03,slot12]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticPairKernel,quadraticUnitVector,view,wedge,scaleKernel]

end Crossed

private theorem cross_face_remove_trailing {R U : Type*} [CommRing R] [IsDomain R] [CommRing U]
    (f : R→+*U) (t A S G : R) (prime : Prime t)
    (zero : f t=0) (unitHead : f A≠0) (fit : A*S=t^3*G) :
    ∃ F : R, S=t^3*F ∧ A*F=G := by
  have hA : ¬t∣A := by
    rintro ⟨Q,hQ⟩
    have h:=congrArg f hQ
    rw [map_mul,zero,zero_mul] at h
    exact unitHead h
  obtain ⟨F,hF⟩:=prime.pow_dvd_of_dvd_mul_left 3 hA (show t^3∣A*S from ⟨G,fit⟩)
  refine ⟨F,hF,mul_left_cancel₀ (pow_ne_zero 3 prime.ne_zero) ?_⟩
  calc
    t^3*(A*F)=A*(t^3*F) := mul_left_comm _ _ _
    _=A*S := by rw [←hF]
    _=t^3*G := fit

private theorem cross_face_remove_residue_scale {R : Type*} [CommRing R] [IsDomain R]
    (a w z l r F : R) (live : (w*z)^3*((2:R)^22*7^4)≠0)
    (scaled : (w*z)^3*((2:R)^46*7^4)*F=(a*w*z)^3*((2:R)^22*7^4*l*r^2)) :
    (2:R)^24*F=a^3*l*r^2 := by
  apply mul_left_cancel₀ live
  calc
    _=(w*z)^3*((2:R)^46*7^4)*F := by ring
    _=(a*w*z)^3*((2:R)^22*7^4*l*r^2) := scaled
    _=_ := by ring

variable {K : Type*} [Field K] [CharZero K]

private theorem cross_face_right_scalar (b : K) (hb : b^2=3) :
    let c:=(3+b)/2
    quadraticCrossDiscriminant c=0 ∧
      quadraticCrossSecond (0:K) c=scaleKernel (-10-6*b) (quadraticPairKernel 0 3) ∧
      16*(c-1)^2*(c-2)^2*(4*c-6)=8*b := by
  let c:=(3+b)/2
  have d : (c-1)*(c-2)=(1:K)/2 := by
    dsimp only [c]
    linear_combination ((1:K)/4)*hb
  have hc : quadraticCrossDiscriminant c=0 := by
    dsimp only [c,quadraticCrossDiscriminant]
    linear_combination ((1:K)/2)*hb
  have h2 : a2 c=c-1 := by
    calc
      _=2*(c-1)*((c-1)*(c-2)) := by unfold a2; ring
      _=_ := by rw [d]; ring
  have h1f : (2*c-1)*(c-2)=c-1 := by
    unfold quadraticCrossDiscriminant at hc
    linear_combination hc
  have h1 : a1 (1:K) c= -2*c*(c-1) := by
    calc
      _= -2*c*((2*c-1)*(c-2)) := by unfold a1; ring
      _=_ := by rw [h1f]
  have s03 : wScale c*(-4*(c-1))+jScale c*a0 1 c*a2 c= -10-6*b := by
    unfold wScale jScale a0
    rw [h2]
    calc
      _=4*(c-1)^3-8*c^2*(c-1)*((c-1)*(c-2)) := by ring
      _=4*(c-1)*(1-2*c) := by rw [d]; ring
      _=_ := by dsimp only [c]; linear_combination (-2:K)*hb
  have s12 : wScale c*(-12*(c-1))-jScale c*(a0 1 c*a2 c-(a1 1 c)^2)=0 := by
    unfold wScale jScale a0
    rw [h2,h1]
    calc
      _=12*(c-1)^3-8*c^2*(c-1)*((c-1)*(c-2)) := by ring
      _=4*(c-1)*quadraticCrossDiscriminant c := by
        rw [d]
        unfold quadraticCrossDiscriminant
        ring
      _=0 := by rw [hc,mul_zero]
  refine ⟨hc,cross_face_second_sparse c (-10-6*b) s03 s12,?_⟩
  calc
    _=16*((c-1)*(c-2))^2*(4*c-6) := by ring
    _=_ := by rw [d]; dsimp only [c]; ring

private theorem cross_face_simple_of_scale (A b : K) (F : K[X]) (hA : A≠0) (hb : b^2=3)
    (fit : C ((2:K)^24)*F=C (A^3)*(C (216*(-10-6*b))+C (104*b)*X)*
      (C (18*(-10-6*b))+C (8*b)*X)^2) :
    F.eval (quadraticSimpleOrdinate b)=0 ∧ F.derivative.eval (quadraticSimpleOrdinate b)≠0 := by
  let k : K := -10-6*b
  let y:=quadraticSimpleOrdinate b
  let L : K[X] := C (216*k)+C (104*b)*X
  let M : K[X] := C (18*k)+C (8*b)*X
  have fit' : C ((2:K)^24)*F=C (A^3)*L*M^2 := fit
  have L0 : L.eval y=0 := by
    simp only [L,k,y,eval_add,eval_mul,eval_C,eval_X,quadraticSimpleOrdinate]
    linear_combination (720:K)*hb
  have M0 : M.eval y=18*k/13 := by
    have h : 216*k+104*b*y=0 := by
      simpa only [L,eval_add,eval_mul,eval_C,eval_X] using L0
    simp only [M,eval_add,eval_mul,eval_C,eval_X]
    linear_combination ((1:K)/13)*h
  have kn : k≠0 := by
    have h : k*(-10+6*b)=(-8:K) := by
      dsimp only [k]
      linear_combination (-36:K)*hb
    intro zero
    rw [zero,zero_mul] at h
    norm_num at h
  have bn : b≠0 := by intro zero; rw [zero] at hb; norm_num at hb
  have Mn : M.eval y≠0 := by
    rw [M0]
    exact div_ne_zero (mul_ne_zero (by norm_num) kn) (by norm_num)
  have Ld : L.derivative.eval y=104*b := by
    simp only [L,derivative_add,derivative_C,derivative_C_mul_X,zero_add,eval_C]
  have dR : (C (A^3)*L*M^2).derivative.eval y=A^3*(104*b)*(M.eval y)^2 := by
    rw [derivative_mul,derivative_C_mul]
    simp only [eval_add,eval_mul,eval_C,eval_pow,Ld,L0,mul_zero,zero_mul,add_zero]
  constructor
  · have e:=congrArg (fun p : K[X]=>p.eval y) fit'
    change (C ((2:K)^24)*F).eval y=(C (A^3)*L*M^2).eval y at e
    simp only [eval_mul,eval_C,eval_pow,L0,mul_zero,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 24 (by norm_num))
  · intro zero
    change F.derivative.eval y=0 at zero
    have e:=congrArg (fun p : K[X]=>p.derivative.eval y) fit'
    change (C ((2:K)^24)*F).derivative.eval y=(C (A^3)*L*M^2).derivative.eval y at e
    rw [derivative_C_mul,eval_mul,eval_C,zero,mul_zero,dR] at e
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hA) (mul_ne_zero (by norm_num) bn))
      (pow_ne_zero 2 Mn)) e.symm

/-- The original clock has an exact diagonal-cubic factor. Its leading
polynomial is exposed with the fixed nonzero scale 2^24, in the original
ordinate, and the literal simple ordinate is read without a jet fit. -/
theorem actual_quadratic_clock_crossed_face (a b : K) (ha : a^2=2) (hb : b^2=3) :
    ∃ F : (K[X])[X], quadraticClockChart a b=C ((X:K[X])^3)*F ∧
      C ((2:K)^24)*F.map (evalRingHom (0:K))=
        C ((quadraticCrossFirst (1+a))^3)*(C (216*(-10-6*b))+C (104*b)*X)*
          (C (18*(-10-6*b))+C (8*b)*X)^2 ∧
      (F.map (evalRingHom (0:K))).eval (quadraticSimpleOrdinate b)=0 ∧
      (F.map (evalRingHom (0:K))).derivative.eval (quadraticSimpleOrdinate b)≠0 := by
  let u : K := 1+a
  let c : K := (3+b)/2
  let k : K := -10-6*b
  let t : (K[X])[X] := C (X:K[X])
  let U : (K[X])[X] := C (C u)
  let D : (K[X])[X] := C (C c)
  let V:=D+t*X
  let p:=quadraticDeflatedCrossKernel t U
  let q:=quadratic_cross_face_right t D X
  let G:=gateOf (cofactors (quadraticCrossGateColumns t p q (W t U) (W t V)))
  let A:= (wScale U*wScale V)^3*((2:(K[X])[X])^46*7^4)
  let A0:= (wScale u*wScale c)^3*((2:K)^46*7^4)
  let m : (K[X])[X]→+*K[X] := mapRingHom (evalRingHom (0:K))
  obtain ⟨hc,sc,lc⟩:=cross_face_right_scalar b hb
  have uc : u^2-2*u-1=0 := by dsimp only [u]; linear_combination ha
  have u1 : u≠1 := by intro e; rw [e] at uc; norm_num at uc
  have u2 : u≠2 := by intro e; rw [e] at uc; norm_num at uc
  have c1 : c≠1 := by
    intro e
    change quadraticCrossDiscriminant c=0 at hc
    rw [e] at hc
    norm_num [quadraticCrossDiscriminant] at hc
  have c2 : c≠2 := by
    intro e
    change quadraticCrossDiscriminant c=0 at hc
    rw [e] at hc
    norm_num [quadraticCrossDiscriminant] at hc
  have wU := cross_clock_w_live u (sub_ne_zero.mpr u1) (sub_ne_zero.mpr u2)
  have wV := cross_clock_w_live c (sub_ne_zero.mpr c1) (sub_ne_zero.mpr c2)
  have A0live : A0≠0 :=
    mul_ne_zero (pow_ne_zero 3 (mul_ne_zero wU wV))
      (mul_ne_zero (pow_ne_zero 46 (by norm_num)) (pow_ne_zero 4 (by norm_num)))
  have tLive : t≠0 := C_ne_zero.mpr (X_ne_zero (R:=K))
  have mt : m t=0 := by simp only [m,t,coe_mapRingHom,map_C,coe_evalRingHom,eval_X,map_zero]
  have mX : m (X:(K[X])[X])=(X:K[X]) := by simp only [m,coe_mapRingHom,map_X]
  have mU : m U=C u := by simp only [m,U,coe_mapRingHom,map_C,coe_evalRingHom,eval_C]
  have mD : m D=C c := by simp only [m,D,coe_mapRingHom,map_C,coe_evalRingHom,eval_C]
  have mV : m V=C c := by
    change m (D+t*X)=C c
    rw [map_add,map_mul,mD,mt,zero_mul,add_zero]
  have mw (x : (K[X])[X]) (z : K) (hx : m x=C z) : m (wScale x)=C (wScale z) := by
    rw [cross_face_w_map m x,hx,←cross_face_w_map (C : K→+*K[X]) z]
  have mA : m A=C A0 := by
    simp only [A,A0,map_mul,map_pow,map_ofNat,mw U u mU,mw V c mV]
  have dC : quadraticCrossDiscriminant D=0 := by
    have h:=congrArg (fun z : K=>(C (C z):(K[X])[X])) hc
    change quadraticCrossDiscriminant (C (C c):(K[X])[X])=0
    simpa only [quadraticCrossDiscriminant,map_mul,map_sub,map_add,map_pow,map_ofNat,map_zero] using h
  have qShape : quadraticDeflatedCrossKernel t V=scaleKernel t q:=
    cross_face_right_factor t D X dC
  have chart : quadraticClockChart a b=tensorValue t (U+V) (U*V) SymmetricSource.coefficients :=
    cross_face_chart_tensor (X:K[X]) (C u) V
  have scaleFit : A*quadraticClockChart a b=t^3*G := by
    change ((wScale U*wScale V)^3*((2:(K[X])[X])^46*7^4))*quadraticClockChart a b=_
    rw [mul_assoc,chart]
    change (wScale U*wScale V)^3*historicalUnprimitiveGate t U V=_
    rw [quadratic_deflated_clock_gate t U V tLive,qShape]
    exact cross_face_gate_scale t t p q (W t U) (W t V)
  have prime : Prime t := by
    change Prime (C (X:K[X]) : (K[X])[X])
    exact Polynomial.prime_C_iff.mpr (Polynomial.prime_X (R:=K))
  have Aunit : IsUnit (m A) := by
    rw [mA]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr A0live)
  obtain ⟨F,hF,hAF⟩:=
    cross_face_remove_trailing m t A (quadraticClockChart a b) G prime mt Aunit.ne_zero scaleFit
  have lp : mapKernel m p=scaleKernel (C (quadraticCrossFirst u)) quadraticCrossE13 := by
    change mapKernel m (quadraticDeflatedCrossKernel t U)=_
    rw [cross_face_left_read m t U mt,mU,←cross_face_first_map (C : K→+*K[X]) u]
  have rq0 : quadraticCrossSecond (0:K[X]) (C c)=scaleKernel (C k) (quadraticPairKernel 0 3) := by
    have h:=cross_face_second_map (C : K→+*K[X]) (0:K) c
    change quadraticCrossSecond (0:K) c=scaleKernel k (quadraticPairKernel 0 3) at sc
    rw [sc,cross_face_kernel_scale,cross_face_pair_map,map_zero] at h
    exact h.symm
  have rq1 : (16*(C c-1)^2*(C c-2)^2*(4*C c-6):K[X])=C (8*b) := by
    simpa only [map_mul,map_sub,map_pow,map_one,map_ofNat] using congrArg (C : K→+*K[X]) lc
  have rq : mapKernel m q=addKernel (scaleKernel (C k) (quadraticPairKernel 0 3))
      (scaleKernel (C (8*b)*X) quadraticCrossE13) := by
    change mapKernel m (quadratic_cross_face_right t D X)=_
    rw [cross_face_right_read m t D X mt,mD,mX,rq0,rq1]
  have readW (x : (K[X])[X]) (r : K) (hx : m x=C r) :
      mapKernel m (W t x)=scaleKernel (C (wScale r)) e23 := by
    rw [W_map,mt,hx,W_at_zero,←cross_face_w_map (C : K→+*K[X]) r]
  let l : K[X] := 216*C k+13*(C (8*b)*X)
  let r : K[X] := 18*C k+C (8*b)*X
  have headG : m G=(C (quadraticCrossFirst u)*C (wScale u)*C (wScale c))^3*
      ((2:K[X])^22*7^4*l*r^2) := by
    change m (gateOf (cofactors (quadraticCrossGateColumns t p q (W t U) (W t V))))=_
    rw [cross_clock_map_gate,cross_clock_map_columns,mt,lp,rq,readW U u mU,readW V c mV]
    exact quadratic_signed_cross_head (C (quadraticCrossFirst u)) (C (wScale u)) (C (wScale c))
      (C k) (C (8*b)*X)
  have outer : (C (wScale u)*C (wScale c))^3*((2:K[X])^46*7^4)*m F=
      (C (quadraticCrossFirst u)*C (wScale u)*C (wScale c))^3*((2:K[X])^22*7^4*l*r^2) := by
    have h:=congrArg m hAF
    change m (A*F)=m G at h
    rw [map_mul,mA,headG] at h
    simpa only [A0,map_mul,map_pow,map_ofNat] using h
  have resLive : (C (wScale u)*C (wScale c))^3*((2:K[X])^22*7^4)≠0 :=
    mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (C_ne_zero.mpr wU) (C_ne_zero.mpr wV)))
      (mul_ne_zero (pow_ne_zero 22 (by norm_num)) (pow_ne_zero 4 (by norm_num)))
  have scaled := cross_face_remove_residue_scale (C (quadraticCrossFirst u)) (C (wScale u))
    (C (wScale c)) l r (m F) resLive outer
  have hl : l=C (216*k)+C (104*b)*X := by
    simp only [l,map_mul,map_ofNat]
    ring
  have hr : r=C (18*k)+C (8*b)*X := by simp only [r,map_mul,map_ofNat]
  have face : C ((2:K)^24)*F.map (evalRingHom (0:K))=
      C ((quadraticCrossFirst (1+a))^3)*(C (216*(-10-6*b))+C (104*b)*X)*
        (C (18*(-10-6*b))+C (8*b)*X)^2 := by
    change C ((2:K)^24)*m F=_
    simpa only [hl,hr,u,k,map_pow,map_ofNat] using scaled
  have ud : quadraticCrossDiscriminant u=3-2*a := by
    dsimp only [u,quadraticCrossDiscriminant]
    linear_combination (2:K)*ha
  have udLive : (3:K)-2*a≠0 := by
    intro h
    have bad : (1:K)=0 := by linear_combination (3+2*a)*h+4*ha
    norm_num at bad
  have uLive : quadraticCrossFirst u≠0 := by
    unfold quadraticCrossFirst
    rw [ud]
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr u1)))
      (pow_ne_zero 2 (sub_ne_zero.mpr u2))) udLive
  obtain ⟨root,simple⟩:=cross_face_simple_of_scale (quadraticCrossFirst u) b (m F) uLive hb face
  refine ⟨F,?_,face,root,simple⟩
  simpa only [t,map_pow] using hF

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
