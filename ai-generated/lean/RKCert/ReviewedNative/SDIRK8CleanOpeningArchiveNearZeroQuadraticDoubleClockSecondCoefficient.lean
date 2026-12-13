module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockGateOrder
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockGateOrder
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSignedCrossHead
import Mathlib.Tactic.Ring

@[expose] public section

/-! After the verified shear, the second gate coefficient
uses only three first-order columns. The sole second-order
input is the skew of the disappearing column. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.PolynomialFourColumnGuard (cofactors)
open VerticalCenter2Model (gateOf)

variable {R : Type*} [CommRing R]

def quadraticDoubleColCoeff (p : Segre.Col R[X]) (i : ℕ) : Segre.Col R :=
  ⟨p.a.coeff i,p.b.coeff i,p.c.coeff i⟩

theorem quadratic_double_col_coeff_zero (p : Segre.Col R[X]) :
    quadraticDoubleColCoeff p 0=mapColumn (evalRingHom (0:R)) p := by
  simp only [quadraticDoubleColCoeff,mapColumn,coe_evalRingHom,coeff_zero_eq_eval_zero]

private theorem double_det_coeff_zero (p q r : Segre.Col R[X]) :
    (Segre.det p q r).coeff 0 =
      Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff q 0)
        (quadraticDoubleColCoeff r 0) := by
  simp only [Segre.det,quadraticDoubleColCoeff,coeff_add,coeff_sub,mul_coeff_zero]

private theorem double_det_coeff_one (p q r : Segre.Col R[X]) :
    (Segre.det p q r).coeff 1 =
      Segre.det (quadraticDoubleColCoeff p 1) (quadraticDoubleColCoeff q 0) (quadraticDoubleColCoeff r 0)+
      Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff q 1) (quadraticDoubleColCoeff r 0)+
      Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff q 0) (quadraticDoubleColCoeff r 1) := by
  simp only [Segre.det,quadraticDoubleColCoeff,coeff_add,coeff_sub,mul_coeff_zero,mul_coeff_one]
  ring

private theorem double_det_skew_projection (q : Segre.Col R) (u a b : R) :
    Segre.det ⟨0,u,0⟩ q ⟨a,b,7*a⟩=u*a*quadraticDoubleClockSkew q := by
  simp only [Segre.det,quadraticDoubleClockSkew]
  ring

private theorem double_col_coeff_shift (q : Segre.Col R[X]) (i : ℕ) :
    quadraticDoubleColCoeff (scale (X:R[X]) q) (i+1)=quadraticDoubleColCoeff q i := by
  simp only [quadraticDoubleColCoeff,scale,coeff_X_mul]

/-- The second coefficient uses the literal shifted gate
in the stock deleted-column order (1,a,d,a*d). -/
theorem quadratic_double_gate_coeff_two (p q r s : Segre.Col R[X]) (u a b : R)
    (hp : quadraticDoubleColCoeff p 0=⟨0,u,0⟩)
    (hq : quadraticDoubleColCoeff q 0=⟨0,0,0⟩)
    (hs : quadraticDoubleColCoeff s 0=⟨a,b,7*a⟩)
    (skew : (X:R[X])^2 ∣ quadraticDoubleClockSkew q) :
    (gateOf (cofactors (![p,q,r,s] : Fin 4→Segre.Col R[X]))).coeff 2 =
      Segre.det (quadraticDoubleColCoeff q 1) (quadraticDoubleColCoeff r 0)
        (quadraticDoubleColCoeff s 0)*
      (-Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff q 1)
        (quadraticDoubleColCoeff r 0)) +
      Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff r 0)
        (quadraticDoubleColCoeff s 0)*
      (Segre.det (quadraticDoubleColCoeff p 1) (quadraticDoubleColCoeff q 1)
        (quadraticDoubleColCoeff s 0) +
       u*a*quadraticDoubleClockSkew (quadraticDoubleColCoeff q 2) +
       Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff q 1)
        (quadraticDoubleColCoeff s 1)) := by
  have qa : q.a.coeff 0=0 := congrArg (fun P : Segre.Col R => P.a) hq
  have qb : q.b.coeff 0=0 := congrArg (fun P : Segre.Col R => P.b) hq
  have qc : q.c.coeff 0=0 := congrArg (fun P : Segre.Col R => P.c) hq
  obtain ⟨A,hA⟩ := X_dvd_iff.mpr qa
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr qb
  obtain ⟨D,hD⟩ := X_dvd_iff.mpr qc
  let j : Segre.Col R[X] := ⟨A,B,D⟩
  have shape : q=scale (X:R[X]) j := cross_head_col_ext _ _ hA hB hD
  have hj (n : ℕ) : quadraticDoubleColCoeff q (n+1)=quadraticDoubleColCoeff j n := by
    rw [shape,double_col_coeff_shift]
  have sk : quadraticDoubleClockSkew (quadraticDoubleColCoeff j 0)=0 := by
    rw [←hj 0]
    have h := X_pow_dvd_iff.mp skew 1 (by decide)
    simpa only [quadraticDoubleClockSkew,quadraticDoubleColCoeff,coeff_sub,coeff_ofNat_mul] using h
  have d0 : (Segre.det p j s).coeff 0=0 := by
    rw [double_det_coeff_zero,hp,hs,double_det_skew_projection,sk,mul_zero]
  let L := Segre.det j r s*(-Segre.det p j r)
  let N := Segre.det p r s*Segre.det p j s
  have e : gateOf (cofactors (![p,q,r,s] : Fin 4→Segre.Col R[X])) =
      (X:R[X])^2*L+X*N := by rw [shape,double_gate_one_scaled_column]
  have hL : ((X:R[X])^2*L).coeff 2=L.coeff 0 := coeff_X_pow_mul L 2 0
  have hN : ((X:R[X])*N).coeff 2=N.coeff 1 := coeff_X_mul N 1
  have mid : Segre.det (quadraticDoubleColCoeff p 0) (quadraticDoubleColCoeff q 2)
      (quadraticDoubleColCoeff s 0)=u*a*quadraticDoubleClockSkew (quadraticDoubleColCoeff q 2) := by
    rw [hp,hs,double_det_skew_projection]
  rw [e,coeff_add,hL,hN]
  dsimp only [L,N]
  simp only [mul_coeff_zero,coeff_neg,mul_coeff_one,d0,mul_zero,add_zero,
    double_det_coeff_zero,double_det_coeff_one,←hj 0,←hj 1,mid]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
