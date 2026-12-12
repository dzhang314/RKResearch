module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1FirstCongruence
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2GateHasse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal center-one second-order Hasse transport. X is formal;
only its value at the actual puncture v-1 approximates the
original diagonal. No value or unit for a jet coefficient is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalCenter2Model (rawGate raw_gate_map rawGateBi raw_gate_bi_eval rawGatePoly raw_gate_poly_eval)

variable {R : Type*} [CommRing R]

private theorem raw_one_bi_at_center (u : R) :
    (rawGateBi u).eval (C (1:R))=rawGatePoly u (1:R) := by
  simpa only [rawGateBi,rawGatePoly,coe_evalRingHom,eval_C,eval_X] using
    raw_gate_map (evalRingHom (C (1:R))) (C (X:R[X])) (C (C u)) (X:(R[X])[X])

noncomputable def centeredOneRawGate (u a : R) : BiPoly R :=
  centered (rawGateBi u) a (1:R)

theorem centered_one_raw_gate_eval (u a x y : R) :
    (centeredOneRawGate u a).eval₂ (evalRingHom x) y=rawGate (x+a) u (y+1) := by
  rw [centeredOneRawGate,centered_eval₂,raw_gate_bi_eval]

theorem centered_one_raw_gate_constant (u a : R) :
    mixedCoeff (centeredOneRawGate u a) 0 0=rawGate a u (1:R) := by
  rw [centeredOneRawGate,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_zero',
    raw_one_bi_at_center,raw_gate_poly_eval]

theorem centered_one_raw_gate_first (u a : R) :
    mixedCoeff (centeredOneRawGate u a) 1 0=(rawGatePoly u (1:R)).derivative.eval a := by
  rw [centeredOneRawGate,centered_mixed_hasse,hasseDeriv_zero',hasseDeriv_one',raw_one_bi_at_center]

noncomputable def rawGateOneSecondPath (u a w : R) : R[X] :=
  C a+C (secondSlope (centeredOneRawGate u a) w)*X+
    C (secondBend (centeredOneRawGate u a) w)*X^2

theorem raw_gate_one_second_path_eval (u a w x : R) :
    (rawGateOneSecondPath u a w).eval x=
      a+x*secondSlope (centeredOneRawGate u a) w+x^2*secondBend (centeredOneRawGate u a) w := by
  simp only [rawGateOneSecondPath,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

/-- Exactly the pitch at the actual rear parameter v, not a root
assumption at the formal center 1. -/
theorem raw_gate_center_one_second_order_of_first [IsDomain R] (g u v a w : R)
    (puncture : v-1≠0) (first : v-1∣g-a)
    (actual : rawGate g u v=0) (literal : rawGate a u (1:R)=0)
    (inverse : w*(rawGatePoly u (1:R)).derivative.eval a=1) :
    (v-1)^3∣g-(rawGateOneSecondPath u a w).eval (v-1) := by
  let η:=v-1
  let P:=centeredOneRawGate u a
  obtain ⟨d,hd⟩:=first
  have diag : g=η*d+a := by
    change g=(v-1)*d+a
    linear_combination hd
  have back : η+1=v := sub_add_cancel v 1
  have atActual : P.eval₂ (evalRingHom (η*d)) η=0 := by
    change (centeredOneRawGate u a).eval₂ (evalRingHom (η*d)) η=0
    rw [centered_one_raw_gate_eval,←diag,back]
    exact actual
  have atCenter : mixedCoeff P 0 0=0 := (centered_one_raw_gate_constant u a).trans literal
  have iw : w*mixedCoeff P 1 0=1 := by
    change w*mixedCoeff (centeredOneRawGate u a) 1 0=1
    rwa [centered_one_raw_gate_first]
  obtain ⟨k,hk⟩:=bivariate_second_order P η d w puncture atCenter atActual iw
  refine ⟨k,?_⟩
  change g-(rawGateOneSecondPath u a w).eval η=η^3*k
  rw [raw_gate_one_second_path_eval,diag]
  change (η*d+a)-(a+η*secondSlope P w+η^2*secondBend P w)=η^3*k
  linear_combination hk

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
