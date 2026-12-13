module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSkew
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSignedCrossHead
import Mathlib.Tactic.Ring

@[expose] public section

/-! A single disappearing column is enough for the double clock
gate: its residual determinant only tests the clock skew. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.PolynomialFourColumnGuard (cofactors)
open VerticalCenter2Model (gateOf)

private theorem double_det_left_scale {R : Type*} [CommRing R] (t : R) (p q r : Segre.Col R) :
    Segre.det (scale t p) q r = t*Segre.det p q r := by
  simp only [Segre.det,scale]
  ring

private theorem double_det_middle_scale {R : Type*} [CommRing R] (t : R) (p q r : Segre.Col R) :
    Segre.det p (scale t q) r = t*Segre.det p q r := by
  simp only [Segre.det,scale]
  ring

private theorem double_gate_one_scaled_column {R : Type*} [CommRing R]
    (t : R) (p q r s : Segre.Col R) :
    gateOf (cofactors (![p,scale t q,r,s] : Fin 4→Segre.Col R)) =
      t^2*(Segre.det q r s*(-Segre.det p q r)) +
        t*(Segre.det p r s*Segre.det p q s) := by
  change Segre.det (scale t q) r s*(-Segre.det p (scale t q) r)-
    (-Segre.det p r s)*Segre.det p (scale t q) s = _
  rw [double_det_left_scale,double_det_middle_scale,double_det_middle_scale]
  ring

variable {K : Type*} [Field K]

theorem quadratic_double_gate_order_two (p q r s : Segre.Col K[X]) (u a b : K)
    (pHead : mapColumn (evalRingHom (0:K)) p = ⟨0,u,0⟩)
    (qHead : mapColumn (evalRingHom (0:K)) q = ⟨0,0,0⟩)
    (sHead : mapColumn (evalRingHom (0:K)) s = ⟨a,b,7*a⟩)
    (skew : (X:K[X])^2 ∣ quadraticDoubleClockSkew q) :
    (X:K[X])^2 ∣ gateOf (cofactors (![p,q,r,s] : Fin 4→Segre.Col K[X])) := by
  let e := evalRingHom (0:K)
  have qa : q.a.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact congrArg (fun x : Segre.Col K => x.a) qHead
  have qb : q.b.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact congrArg (fun x : Segre.Col K => x.b) qHead
  have qc : q.c.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact congrArg (fun x : Segre.Col K => x.c) qHead
  obtain ⟨A,hA⟩ := X_dvd_iff.mpr qa
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr qb
  obtain ⟨D,hD⟩ := X_dvd_iff.mpr qc
  let j : Segre.Col K[X] := ⟨A,B,D⟩
  have shape : q = scale (X:K[X]) j := cross_head_col_ext _ _ hA hB hD
  have sk : quadraticDoubleClockSkew (mapColumn e j) = 0 := by
    have h := X_pow_dvd_iff.mp skew 1 (by decide)
    rw [shape,quadratic_double_skew_scale,coeff_X_mul,coeff_zero_eq_eval_zero] at h
    change e (quadraticDoubleClockSkew j) = 0 at h
    rwa [quadratic_double_skew_map] at h
  have rel : (mapColumn e j).c = 7*(mapColumn e j).a := sub_eq_zero.mp sk
  have detZero : (X:K[X]) ∣ Segre.det p j s := by
    apply X_dvd_iff.mpr
    rw [coeff_zero_eq_eval_zero]
    change e (Segre.det p j s) = 0
    have read : e (Segre.det p j s) = Segre.det (mapColumn e p) (mapColumn e j) (mapColumn e s) := by
      simp only [Segre.det,mapColumn,map_mul,map_sub,map_add]
    have p0 : mapColumn e p = ⟨0,u,0⟩ := pHead
    have s0 : mapColumn e s = ⟨a,b,7*a⟩ := sHead
    rw [read,p0,s0]
    simp only [Segre.det,rel]
    ring
  rw [shape,double_gate_one_scaled_column]
  refine dvd_add (dvd_mul_right _ _) ?_
  rw [pow_two]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right detZero _)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
