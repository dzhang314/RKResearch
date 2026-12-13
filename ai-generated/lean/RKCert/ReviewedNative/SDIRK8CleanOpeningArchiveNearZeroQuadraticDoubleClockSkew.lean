module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockCrossedFace
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockCrossedFace
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSignedCrossHead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSparseMomentReads
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! In the left E23 direction the clock minus seven times strict
is a diagonal multiple of the actual mass read. The only
additional term has two diagonal factors. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (a0 a1 a2 basisMoment readTerminal wedge)
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel exteriorValue exteriorPolar pairPush)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
  (W_map Y_map mapColumn mapKernel wScale e23 basisTwo basisThree)
open RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)
open IntegralWord (affine)

section Ring

variable {R : Type*} [CommRing R]

def quadraticDoubleClockSkew (p : Segre.Col R) : R := p.c - 7*p.a

private theorem double_contract_sub (p q : Kernels R) :
    ArchiveQ0.ExteriorPencil.contract (fun i j => p i j-q i j) =
      ArchiveQ0.ExteriorPencil.contract p-ArchiveQ0.ExteriorPencil.contract q := by
  simp only [ArchiveQ0.ExteriorPencil.contract]
  ring

private theorem double_contract_mul (a : R) (p : Kernels R) :
    ArchiveQ0.ExteriorPencil.contract (fun i j => a*p i j) =
      a*ArchiveQ0.ExteriorPencil.contract p := by
  simp only [ArchiveQ0.ExteriorPencil.contract]
  ring

private theorem exterior_left_E23 (m q : Kernels R) :
    exteriorValue m e23 q = pairPush m q 2 3 := by
  rw [←quadratic_pair_kernel_E23]
  exact quadratic_contract_simple (pairPush m q) 2 3 (by decide)

theorem quadratic_double_clock_skew_E23 (g : R) (q : Kernels R) :
    quadraticDoubleClockSkew (Y g e23 q) =
      (3*g)*(Y g e23 q).b-g^2*pairPush (wordBasis g []) q 2 3 := by
  let M := wordBasis g []
  let T := wordBasis g [none]
  let L := wordBasis g [some 0]
  have t₂ (j : Fin 4) : T 2 j = M 3 j-g*M 2 j := rfl
  have l₂ (j : Fin 4) : L 2 j = 3*(T 2 j+g*M 2 j) := by
    change (3 : R)*1*basisMoment j 3-0*basisMoment j 2 =
      3*(basisMoment j 3-g*basisMoment j 2+g*basisMoment j 2)
    ring
  have l₃ (j : Fin 4) : L 3 j = 4*(T 3 j+g*M 3 j) := by
    change (4 : R)*1*basisMoment j 4-0*basisMoment j 3 =
      4*(basisMoment j 4-g*basisMoment j 3+g*basisMoment j 3)
    ring
  let row (m : Kernels R) : Kernels R := fun i j => wedge (m 2) (m 3) i j*q i j
  have entry (i j : Fin 4) : row (addKernel L T) i j-row L i j-row T i j-7*row T i j =
      (3*g)*(row (addKernel M T) i j-row M i j-row T i j)-g^2*row M i j := by
    simp only [row,addKernel,wedge,l₂,l₃,t₂]
    ring
  have h := congrArg ArchiveQ0.ExteriorPencil.contract
    (show (fun i j => row (addKernel L T) i j-row L i j-row T i j-7*row T i j) =
      (fun i j => (3*g)*(row (addKernel M T) i j-row M i j-row T i j)-g^2*row M i j)
      from funext fun i => funext (entry i))
  simp only [double_contract_sub,double_contract_mul] at h
  change exteriorPolar L T e23 q-7*exteriorValue T e23 q =
    (3*g)*exteriorPolar M T e23 q-g^2*pairPush M q 2 3
  simp only [exteriorPolar,exterior_left_E23]
  exact h

private theorem double_Y_add_left (g : R) (p q t : Kernels R) :
    Y g (addKernel p q) t = add (Y g p t) (Y g q t) := by
  have e : addKernel p q = subKernel p (scaleKernel (-1 : R) q) := by
    funext i j
    simp only [addKernel,subKernel,scaleKernel]
    ring
  rw [e,Y_sub_left,Y_scale_left]
  apply cross_head_col_ext <;> simp [subColumn,add,scale]

private theorem double_skew_add (p q : Segre.Col R) :
    quadraticDoubleClockSkew (add p q) = quadraticDoubleClockSkew p+quadraticDoubleClockSkew q := by
  simp only [quadraticDoubleClockSkew,add]
  ring

theorem quadratic_double_skew_scale (a : R) (p : Segre.Col R) :
    quadraticDoubleClockSkew (scale a p) = a*quadraticDoubleClockSkew p := by
  simp only [quadraticDoubleClockSkew,scale]
  ring

theorem quadratic_double_skew_map {S : Type*} [CommRing S] (e : R→+*S) (p : Segre.Col R) :
    e (quadraticDoubleClockSkew p) = quadraticDoubleClockSkew (mapColumn e p) := by
  simp only [quadraticDoubleClockSkew,mapColumn,map_sub,map_mul,map_ofNat]

private theorem double_left_W_shape (g u : R) :
    ∃ H : Kernels R, W g u = addKernel (scaleKernel (wScale u) e23)
      (addKernel (scaleKernel (g*(-(a1 (1:R) u*a2 u))) quadraticCrossE13) (scaleKernel (g^2) H)) := by
  let a := a0 (1:R) u
  let b := a1 (1:R) u
  let c := a2 u
  refine ⟨quadraticSkew (-(g^2)*a^2) (-g*(a*b)) (-(a*c)) (a*c-b^2) 0 0,?_⟩
  rw [quadratic_W_shape]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticScaledW,quadraticSkew,scaleKernel,addKernel,wScale,e23,basisTwo,basisThree,
      ArchiveQ0.ExteriorPencil.view,wedge,quadraticCrossE13,a,b,c] <;> ring

end Ring

variable {K : Type*} [Field K]

theorem quadratic_double_left_clock_skew_order (u : K[X]) (q : Kernels K[X])
    (massHead : (Y (0:K) e23 (mapKernel (evalRingHom 0) q)).b = 0)
    (skewHead : quadraticDoubleClockSkew
      (Y (0:K) quadraticCrossE13 (mapKernel (evalRingHom 0) q)) = 0) :
    (X : K[X])^2 ∣ quadraticDoubleClockSkew (Y (X:K[X]) (W X u) q) := by
  let e := evalRingHom (0:K)
  have m23 : mapKernel e (e23 : Kernels K[X]) = e23 := by
    rw [←quadratic_pair_kernel_E23 (R:=K[X]),cross_face_pair_map,quadratic_pair_kernel_E23]
  have mass : (X : K[X]) ∣ (Y (X:K[X]) e23 q).b := by
    apply X_dvd_iff.mpr
    rw [coeff_zero_eq_eval_zero]
    change (mapColumn e (Y (X:K[X]) e23 q)).b = 0
    rw [Y_map,show e (X:K[X]) = 0 from eval_X,m23]
    exact massHead
  have skew : (X : K[X]) ∣ quadraticDoubleClockSkew (Y (X:K[X]) quadraticCrossE13 q) := by
    apply X_dvd_iff.mpr
    rw [coeff_zero_eq_eval_zero]
    change e (quadraticDoubleClockSkew (Y (X:K[X]) quadraticCrossE13 q)) = 0
    rw [quadratic_double_skew_map,Y_map,show e (X:K[X]) = 0 from eval_X,cross_face_E13_map]
    exact skewHead
  have e23Order : (X:K[X])^2 ∣ quadraticDoubleClockSkew (Y (X:K[X]) e23 q) := by
    rw [quadratic_double_clock_skew_E23]
    refine dvd_sub ?_ (dvd_mul_right _ _)
    rw [mul_assoc,pow_two]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ mass) _
  obtain ⟨H,hH⟩ := double_left_W_shape (X:K[X]) u
  rw [hH,double_Y_add_left,double_Y_add_left,Y_scale_left,Y_scale_left,Y_scale_left,
    double_skew_add,double_skew_add,quadratic_double_skew_scale,quadratic_double_skew_scale,
    quadratic_double_skew_scale]
  refine dvd_add (dvd_mul_of_dvd_right e23Order _) (dvd_add ?_ (dvd_mul_right _ _))
  rw [mul_assoc,pow_two]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right skew _)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
