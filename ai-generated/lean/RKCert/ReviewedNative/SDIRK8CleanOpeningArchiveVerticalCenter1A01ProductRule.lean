module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Direct
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MomentCofactors
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

@[expose] public section

/-! Independent stock product-rule read of the center-one tangent.
R0 and R1 vanish at the fixed exact cubic root, leaving two moving
cofactors. The factor g^6 is retained, with no cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (exact_clean_center_one_raw_R01_zero_on_cubic)
open VerticalCenter2Model (rawGate raw_gate_map gateOf)

variable {R : Type*} [CommRing R]

noncomputable def centerOneCofactorRearPoly (g u : R) (i : Fin 4) : R[X] :=
  archiveRawNormalizedR (C g) (C u) (X:R[X]) i

noncomputable def centerOneRawGateRearPoly (g u : R) : R[X] :=
  rawGate (C g) (C u) (X:R[X])

theorem center_one_cofactor_rear_eval (g u v : R) (i : Fin 4) :
    (centerOneCofactorRearPoly g u i).eval v=archiveRawNormalizedR g u v i := by
  simpa only [centerOneCofactorRearPoly,Polynomial.coe_evalRingHom,eval_C,eval_X] using
    archive_raw_normalized_R_map (evalRingHom v) (C g) (C u) (X:R[X]) i

theorem center_one_raw_rear_taylor (g u : R) :
    taylor (1:R) (centerOneRawGateRearPoly g u)=rawGate (C g) (C u) (X+C (1:R)) := by
  rw [Polynomial.taylor_apply]
  change (eval₂RingHom (C : R→+*R[X]) (X+C (1:R)))
    (rawGate (C g) (C u) (X:R[X]))=_
  simpa only [Polynomial.coe_eval₂RingHom,eval₂_C,eval₂_X] using
    raw_gate_map (eval₂RingHom (C : R→+*R[X]) (X+C (1:R))) (C g) (C u) (X:R[X])

theorem center_one_A01_eq_raw_rear_derivative (g u : R) :
    g^6*centerOneA01 g u=(centerOneRawGateRearPoly g u).derivative.eval 1 := by
  have factor : rawGate (C g) (C u) (X+C (1:R))=
      C (g^6)*historicalUnprimitiveGate (C g) (C u) (X+C (1:R)) := by
    rw [raw_gate_as_historical_unprimitive,map_pow]
  rw [←taylor_coeff_one,center_one_raw_rear_taylor,factor,coeff_C_mul,center_one_A01_read]

/-- The original Segre sign is +dR0·R3−dR1·R2. There is no
nonzero-coordinate assumption on R2 or R3. -/
theorem center_one_raw_rear_product_rule (g u : R)
    (zero0 : archiveRawNormalizedR g u (1:R) 0=0)
    (zero1 : archiveRawNormalizedR g u (1:R) 1=0) :
    (centerOneRawGateRearPoly g u).derivative.eval 1=
      archiveRawNormalizedR g u (1:R) 3*(centerOneCofactorRearPoly g u 0).derivative.eval 1-
      archiveRawNormalizedR g u (1:R) 2*(centerOneCofactorRearPoly g u 1).derivative.eval 1 := by
  let P:=centerOneCofactorRearPoly g u
  change ((P 0*P 3-P 1*P 2).derivative.eval 1)=_
  have read (i : Fin 4) : (P i).eval (1:R)=archiveRawNormalizedR g u (1:R) i :=
    center_one_cofactor_rear_eval g u 1 i
  rw [derivative_sub,derivative_mul (f:=P 0) (g:=P 3),derivative_mul (f:=P 1) (g:=P 2)]
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,read,zero0,zero1,
    zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem center_one_A01_product_rule_on_cubic [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    a^6*centerOneA01 a u=
      archiveRawNormalizedR a u (1:R) 3*(centerOneCofactorRearPoly a u 0).derivative.eval 1-
      archiveRawNormalizedR a u (1:R) 2*(centerOneCofactorRearPoly a u 1).derivative.eval 1 := by
  obtain ⟨h0,h1⟩:=exact_clean_center_one_raw_R01_zero_on_cubic a u clean root
  rw [center_one_A01_eq_raw_rear_derivative,center_one_raw_rear_product_rule a u h0 h1]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
