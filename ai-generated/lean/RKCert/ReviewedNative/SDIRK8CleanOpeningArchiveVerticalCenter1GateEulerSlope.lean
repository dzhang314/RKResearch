module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CofactorEuler
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01PathSlope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The implicit first slope is exactly a² in the original lifted
ring. The only inverse used is the already named diagonal gate
inverse; neither A01 nor a cofactor is divided out. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalHistorical (centerOneA01 centerOneCofactorDiagPoly centerOneCofactorRearPoly
  center_one_A01_product_rule_on_cubic center_one_raw_R01_euler_tangent_zero)
open VerticalCenter1Sparse (exact_clean_center_one_raw_R01_zero_on_cubic)
open VerticalCenter2Model (rawGatePoly rawGate)

variable {R : Type*} [CommRing R]

theorem center_one_cofactor_diag_eval (u a : R) (i : Fin 4) :
    (centerOneCofactorDiagPoly u i).eval a=archiveRawNormalizedR a u (1:R) i := by
  simpa only [centerOneCofactorDiagPoly,coe_evalRingHom,eval_X,eval_C,map_one] using
    archive_raw_normalized_R_map (evalRingHom a) (X:R[X]) (C u) (1:R[X]) i

private theorem center_one_gate_diag_product_rule (u a : R)
    (z₀ : archiveRawNormalizedR a u (1:R) 0=0)
    (z₁ : archiveRawNormalizedR a u (1:R) 1=0) :
    (rawGatePoly u (1:R)).derivative.eval a=
      archiveRawNormalizedR a u (1:R) 3*(centerOneCofactorDiagPoly u 0).derivative.eval a-
      archiveRawNormalizedR a u (1:R) 2*(centerOneCofactorDiagPoly u 1).derivative.eval a := by
  let P:=centerOneCofactorDiagPoly u
  have e : rawGatePoly u (1:R)=P 0*P 3-P 1*P 2 := by
    rw [rawGatePoly,map_one]
    rfl
  have read (i : Fin 4) : (P i).eval a=archiveRawNormalizedR a u (1:R) i :=
    center_one_cofactor_diag_eval u a i
  rw [e,derivative_sub,derivative_mul (f:=P 0) (g:=P 3),derivative_mul (f:=P 1) (g:=P 2)]
  simp only [eval_add,eval_sub,eval_mul,read,z₀,z₁,zero_mul,add_zero]
  ring

theorem center_one_gate_euler_balance [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    a^6*centerOneA01 a u=-(a^2*(rawGatePoly u (1:R)).derivative.eval a) := by
  obtain ⟨z₀,z₁⟩:=exact_clean_center_one_raw_R01_zero_on_cubic a u clean root
  obtain ⟨t₀,t₁⟩:=center_one_raw_R01_euler_tangent_zero a u clean root
  rw [center_one_A01_product_rule_on_cubic a u clean root,center_one_gate_diag_product_rule u a z₀ z₁]
  linear_combination archiveRawNormalizedR a u (1:R) 3*t₀-
    archiveRawNormalizedR a u (1:R) 2*t₁

theorem center_one_gate_slope_eq_square [IsDomain R] [CharZero R] (a u w : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (inverse : w*(rawGatePoly u (1:R)).derivative.eval a=1) :
    secondSlope (centeredOneRawGate u a) w=a^2 := by
  rw [center_one_gate_slope_formula,center_one_gate_euler_balance a u clean root]
  linear_combination a^2*inverse

theorem center_one_actual_first_square_path [IsDomain R] [CharZero R] (g u v a w : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (puncture : v-1≠0) (first : v-1∣g-a) (actual : rawGate g u v=0)
    (inverse : w*(rawGatePoly u (1:R)).derivative.eval a=1) :
    (v-1)^2∣g-(a+(v-1)*a^2) := by
  let η:=v-1
  obtain ⟨z₀,z₁⟩:=exact_clean_center_one_raw_R01_zero_on_cubic a u clean root
  have literal : rawGate a u (1:R)=0 := by
    simp only [rawGate,VerticalCenter2Model.gateOf,z₀,z₁,zero_mul,sub_zero]
  obtain ⟨q,hq⟩:=raw_gate_center_one_second_order_of_first g u v a w
    puncture first actual literal inverse
  rw [raw_gate_one_second_path_eval,center_one_gate_slope_eq_square a u w clean root inverse] at hq
  let b:=secondBend (centeredOneRawGate u a) w
  change g-(a+η*a^2+η^2*b)=η^3*q at hq
  change η^2∣g-(a+η*a^2)
  refine ⟨b+η*q,?_⟩
  linear_combination hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
