module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSparseMomentReads
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Constant heads of the *divided* crossed kernels for the
quadratic family. Only the opposite opening's constant and
linear coefficients are needed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (a0 a1 a2 wedge)
open ArchiveQ0.ExteriorPencil (Kernels view addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (jScale wScale e23 mapKernel W_map W_at_zero)
open RKResearch.Certified.FiniteBranchSeparation

private theorem map_quadratic_scale {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (s : R) (p : Kernels R) :
    mapKernel f (scaleKernel s p)=scaleKernel (f s) (mapKernel f p) := by
  funext i j
  simp only [mapKernel,scaleKernel,map_mul]

private theorem map_quadratic_add {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (p q : Kernels R) :
    mapKernel f (addKernel p q)=addKernel (mapKernel f p) (mapKernel f q) := by
  funext i j
  simp only [mapKernel,addKernel,map_add]

private theorem map_quadratic_E13 {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) :
    mapKernel f quadraticCrossE13=quadraticCrossE13 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mapKernel,quadraticCrossE13]

private theorem map_quadratic_second {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (g v : R) :
    mapKernel f (quadraticCrossSecond g v)=quadraticCrossSecond (f g) (f v) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapKernel,quadraticCrossSecond,wScale,jScale,a0,a1,a2,map_ofNat]

private theorem quadratic_second_zero {K : Type*} [Field K] [CharZero K] (c : K)
    (hc : quadraticCrossDiscriminant c=0) :
    quadraticCrossSecond (0:K) c=scaleKernel (8-12*c) (quadraticPairKernel 0 3) := by
  have F : 2*c^2-6*c+3=0 := hc
  have z : (c-1)*(c-2)=1/2 := by linear_combination (1/2:K)*F
  have c2 : a2 c=c-1 := by
    calc
      _=(c-1)*(2*((c-1)*(c-2))) := by unfold a2; ring
      _=_ := by rw [z]; ring
  have c0 : a0 (1:K) c=9*c-6 := by unfold a0; linear_combination (c+2)*F
  have c1 : a1 (1:K) c=3-4*c := by unfold a1; linear_combination (-2*c-1)*F
  have w : wScale c=1/2-c := by
    unfold wScale
    rw [c2]
    linear_combination -(1/2:K)*F
  have j : jScale c=8-4*c := by unfold jScale; ring
  have h03 : wScale c*(-4*(c-1))+jScale c*a0 (1:K) c*a2 c=8-12*c := by
    rw [w,j,c0,c2]
    linear_combination (-18*c+14)*F
  have h12 : wScale c*(-12*(c-1))-jScale c*(a0 (1:K) c*a2 c-(a1 (1:K) c)^2)=0 := by
    rw [w,j,c0,c1,c2]
    linear_combination (-14*c+10)*F
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [quadraticCrossSecond,quadraticPairKernel,quadraticUnitVector,scaleKernel,
      view,wedge] <;>
    first | linear_combination h03 | linear_combination (-1)*h03 |
      linear_combination h12 | linear_combination (-1)*h12

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem quadratic_W_head (v : K[X]) :
    mapKernel (evalRingHom (0:K)) (W (X:K[X]) v)=scaleKernel (wScale (v.coeff 0)) e23 := by
  rw [W_map]
  simp only [coe_evalRingHom,eval_X,←coeff_zero_eq_eval_zero,W_at_zero]

omit [CharZero K] in
theorem quadratic_cross_left_head (u : K[X]) :
    ∃ P : Kernels K[X],quadraticCross (X:K[X]) u=scaleKernel X P ∧
      mapKernel (evalRingHom (0:K)) P=scaleKernel (quadraticCrossFirst (u.coeff 0)) quadraticCrossE13 := by
  let P := addKernel (scaleKernel (X:K[X]) (quadraticCrossSecond X u))
    (scaleKernel (quadraticCrossFirst u) quadraticCrossE13)
  refine ⟨P,?_,?_⟩
  · rw [quadratic_cross_shape]
    funext i j
    simp only [P,addKernel,scaleKernel]
    ring
  · let f:=evalRingHom (0:K)
    have first : f (quadraticCrossFirst u)=quadraticCrossFirst (u.coeff 0) := by
      simp only [quadraticCrossFirst,quadraticCrossDiscriminant,map_mul,map_pow,map_add,
        map_sub,map_one,map_ofNat,f,coe_evalRingHom,←coeff_zero_eq_eval_zero]
    change mapKernel f P=_
    dsimp only [P]
    rw [map_quadratic_add,map_quadratic_scale,map_quadratic_scale,first,map_quadratic_E13]
    funext i j
    simp only [f,coe_evalRingHom,eval_X,addKernel,scaleKernel,zero_mul,zero_add]

theorem quadratic_cross_right_head (v : K[X]) (b s : K) (hb : b^2=3)
    (v0 : v.coeff 0=(3+b)/2) (v1 : v.coeff 1=s) :
    ∃ Q : Kernels K[X],quadraticCross (X:K[X]) v=scaleKernel (X^2) Q ∧
      mapKernel (evalRingHom (0:K)) Q=
        addKernel (scaleKernel (8-12*((3+b)/2)) (quadraticPairKernel 0 3))
          (scaleKernel (8*b*s) quadraticCrossE13) := by
  let c : K := (3+b)/2
  have cRel : quadraticCrossDiscriminant c=0 := by
    unfold quadraticCrossDiscriminant c
    linear_combination (1/2:K)*hb
  let f:=evalRingHom (0:K)
  have eV : f v=c := by simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero,c] using v0
  have vRel : (quadraticCrossDiscriminant v).coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero]
    change f (quadraticCrossDiscriminant v)=0
    simpa only [quadraticCrossDiscriminant,map_add,map_sub,map_mul,map_pow,map_ofNat,eV] using cRel
  obtain ⟨r,hr⟩:=X_dvd_iff.mpr vRel
  have one : (quadraticCrossDiscriminant v).coeff 1=(4*c-6)*s := by
    unfold quadraticCrossDiscriminant
    rw [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,pow_two,mul_coeff_one,v0,v1,
      show (3:K[X])=C (3:K) from (map_ofNat (C:K→+*K[X]) 3).symm,coeff_C_succ]
    unfold c
    ring
  have eR : f r=(4*c-6)*s := by
    simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero,hr,coeff_X_mul] using one
  have pair : (c-1)*(c-2)=1/2 := by
    unfold quadraticCrossDiscriminant at cRel
    linear_combination (1/2:K)*cRel
  have scaleRead : f (16*(v-1)^2*(v-2)^2*r)=8*b*s := by
    simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,eV,eR]
    calc
      _=16*((c-1)*(c-2))^2*((4*c-6)*s) := by ring
      _=_ := by rw [pair]; unfold c; ring
  let Q:=addKernel (quadraticCrossSecond X v)
    (scaleKernel (16*(v-1)^2*(v-2)^2*r) quadraticCrossE13)
  refine ⟨Q,?_,?_⟩
  · rw [quadratic_cross_shape]
    funext i j
    simp only [Q,quadraticCrossFirst,addKernel,scaleKernel,hr]
    ring
  · change mapKernel f Q=_
    dsimp only [Q]
    rw [map_quadratic_add,map_quadratic_second,map_quadratic_scale,
      show f (X:K[X])=0 from eval_X,eV,quadratic_second_zero c cRel,scaleRead,map_quadratic_E13]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
