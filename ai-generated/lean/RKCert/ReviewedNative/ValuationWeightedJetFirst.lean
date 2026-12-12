module

public import RKCert.ReviewedNative.ValuationWeightedGateFiniteJet
public import RKCert.ReviewedNative.ValuationBivariateFirstRead
import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! The first coefficient of the normalized weighted implicit
jet is minus the original rear coefficient. Higher coefficients
and the evaluated puncture never enter this calculation. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R]

private theorem weighted_gate_B_constant (d : R) (P : BiPoly R) :
    mixedCoeff (weightedGateB d P) 0 0=mixedCoeff P 0 1 := by
  let e : (R[X])[X]→+*R[X]:=evalRingHom (0:R[X])
  let f:=weightedInnerGate d
  let y:=weightedRearGate d
  have ef : e.comp f=compRingHom (C d*X) := by
    apply RingHom.ext
    intro t
    change e (C (t.comp (C d*X)))=t.comp (C d*X)
    exact eval_C
  have ey : e y=0 := by
    simp only [e,y,weightedRearGate,coe_evalRingHom,eval_mul,eval_C,eval_X,mul_zero]
  have c : (weightedGateB d P).coeff 0=(P.divX.coeff 0).comp (C d*X) := by
    rw [coeff_zero_eq_eval_zero]
    change e (P.divX.eval₂ f y)=_
    rw [hom_eval₂,ef,ey,eval₂_at_zero,coe_compRingHom_apply]
  have dz : ((C d*X):R[X]).eval 0=0 := by
    simp only [eval_mul,eval_C,eval_X,mul_zero]
  change ((weightedGateB d P).coeff 0).coeff 0=(P.coeff 1).coeff 0
  rw [c,coeff_zero_eq_eval_zero,eval_comp,dz,←coeff_zero_eq_eval_zero,coeff_divX]

private theorem monic_bivariate_jet_first (A : R[X]) (B : BiPoly R) (n : ℕ) (pos : 0<n) :
    (monicBivariateJet A B n).coeff 1= -mixedCoeff B 0 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have b:= (bivariate_curve_initial B (0:R[X]) (X:R[X]) (by simp) (by simp)).1
      have h : (monicBivariateCurve A B 0).coeff 1=mixedCoeff B 0 0 := by
        simp only [monicBivariateCurve,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add,coeff_X_mul]
        exact b
      change (0+C (-(monicBivariateCurve A B 0).coeff 1)*X^1).coeff 1=_
      rw [zero_add,coeff_C_mul_X_pow,if_pos rfl,h]
    | succ k =>
      let Z:=monicBivariateJet A B (k+1)
      change (Z+C (-(monicBivariateCurve A B Z).coeff (k+1+1))*X^(k+1+1)).coeff 1=_
      rw [coeff_add,coeff_C_mul_X_pow,ite_eq_right (show (1:ℕ)≠k+1+1 by omega),add_zero]
      exact ih (by omega)

theorem normalized_weighted_jet_first (d : R) (P : BiPoly R) (n : ℕ) (pos : 0<n) :
    (normalizedWeightedJet d P n).coeff 1= -mixedCoeff P 0 1 := by
  rw [normalizedWeightedJet,monic_bivariate_jet_first _ _ _ pos,weighted_gate_B_constant]

end RKResearch.Certified.ValuationFiniteJet
