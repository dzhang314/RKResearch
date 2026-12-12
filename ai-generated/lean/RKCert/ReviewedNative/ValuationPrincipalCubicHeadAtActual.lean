module

public import RKCert.ReviewedNative.ValuationFiniteImplicitJet
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Transport one formal cubic coefficient to a principal-power
quotient at the actual moving point. The unknown cubic correction
to the diagonal is retained as the same t across every cofactor. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

/-- Only the actual nonzero puncture is cancelled. The input
formal polynomial pays its own cubic factor before evaluation,
and the difference quotient reduces to the derivative at the
common residue of the center, candidate and actual point. -/
theorem principal_cubic_head_at_actual (p P : R[X]) (g z a v t h : R)
    (puncture : v≠0) (vsmall : IsLocalRing.residue R v=0)
    (sameG : IsLocalRing.residue R g=IsLocalRing.residue R z)
    (sameA : IsLocalRing.residue R z=IsLocalRing.residue R a)
    (near : g-z=v^3*t) (formal : (X:R[X])^3∣P)
    (candidate : P.eval v=p.eval z) (actual : p.eval g=v^3*h) :
    IsLocalRing.residue R h=
      IsLocalRing.residue R (P.coeff 3)+
        IsLocalRing.residue R t*IsLocalRing.residue R (p.derivative.eval a) := by
  let ρ:=IsLocalRing.residue R
  obtain ⟨Q,hQ⟩:=formal
  obtain ⟨q,hd,hq⟩:=divided_difference p z
  have atV : p.eval z=v^3*Q.eval v := by
    rw [←candidate,hQ,eval_mul,eval_pow,eval_X]
  have sameD : ρ (q.eval g)=ρ (p.derivative.eval a) := calc
    _=(q.map ρ).eval (ρ g) := (eval_map_apply ρ (p:=q) g).symm
    _=(q.map ρ).eval (ρ z) := by rw [show ρ g=ρ z from sameG]
    _=ρ (q.eval z) := eval_map_apply ρ (p:=q) z
    _=ρ (p.derivative.eval z) := by rw [hq]
    _=_ := by rw [←eval_map_apply,←eval_map_apply,show ρ z=ρ a from sameA]
  have coeff : P.coeff 3=Q.coeff 0 := by
    rw [hQ]
    simpa only [Nat.zero_add] using coeff_X_pow_mul Q 3 0
  have sameH : ρ (Q.eval v)=ρ (P.coeff 3) := calc
    _=(Q.map ρ).eval (ρ v) := (eval_map_apply ρ (p:=Q) v).symm
    _=(Q.map ρ).coeff 0 := by rw [show ρ v=0 from vsmall,coeff_zero_eq_eval_zero]
    _=ρ (Q.coeff 0) := by rw [coeff_map]
    _=_ := by rw [coeff]
  have e:=hd g
  rw [actual,atV,near] at e
  have div : h=Q.eval v+t*q.eval g := by
    apply mul_left_cancel₀ (pow_ne_zero 3 puncture)
    linear_combination e
  change ρ h=_
  simpa only [map_add,map_mul,sameD,sameH] using congrArg ρ div

end RKResearch.Certified.ValuationFiniteJet
