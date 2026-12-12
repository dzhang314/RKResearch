module

public import RKCert.ReviewedNative.ValuationWeightedGateNormalization
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only evaluation at an actual point introduces the named
inverse of the original gate derivative. The normalized formal
polynomial itself does not require any inverse or field. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R]

theorem weighted_gate_eval (d x y : R) (p : BiPoly R) :
    (weightedGate d p).eval₂ (evalRingHom x) y=
      p.eval₂ (evalRingHom (d*x)) (d^2*y) := by
  let e:=eval₂RingHom (evalRingHom x) y
  have inner : e.comp (weightedInnerGate d)=evalRingHom (d*x) := by
    apply RingHom.ext
    intro q
    simp only [e,RingHom.comp_apply,weightedInnerGate,coe_eval₂RingHom,eval₂_C,
      coe_compRingHom_apply,coe_evalRingHom,eval_comp,eval_mul,eval_C,eval_X]
  have rear : e (weightedRearGate d)=d^2*y := by
    simp only [e,weightedRearGate,coe_eval₂RingHom,eval₂_mul,eval₂_C,
      coe_evalRingHom,eval_C,eval₂_X]
  change e (p.eval₂ (weightedInnerGate d) (weightedRearGate d))=_
  rw [hom_eval₂,inner,rear]

theorem normalized_weighted_gate_eval (d x y : R) (p : BiPoly R)
    (h₀ : mixedCoeff p 0 0=0) (h₁ : mixedCoeff p 1 0=d) :
    p.eval₂ (evalRingHom (d*x)) (d^2*y)=
      d^2*(normalizedWeightedGate d p).eval₂ (evalRingHom x) y := by
  rw [←weighted_gate_eval d x y p,weighted_gate_normalization d p h₀ h₁,eval₂_mul,eval₂_C,
    coe_evalRingHom,eval_C]

/-- The same actual gate root becomes a root in the rescaled
coordinates. The inverse enters here and is not an arithmetic
input to the formal coefficient recursion. -/
theorem normalized_weighted_gate_at_root (d w x η : R) (p : BiPoly R)
    (h₀ : mixedCoeff p 0 0=0) (h₁ : mixedCoeff p 1 0=d)
    (inverse : w*d=1) (root : p.eval₂ (evalRingHom x) η=0) :
    (normalizedWeightedGate d p).eval₂ (evalRingHom (w*x)) (w^2*η)=0 := by
  have dw : d*w=1 := by rw [mul_comm,inverse]
  have xread : d*(w*x)=x := by rw [←mul_assoc,dw,one_mul]
  have yread : d^2*(w^2*η)=η := by rw [←mul_assoc,←mul_pow,dw,one_pow,one_mul]
  let z:=(normalizedWeightedGate d p).eval₂ (evalRingHom (w*x)) (w^2*η)
  have z0 : d^2*z=0 := by
    change d^2*(normalizedWeightedGate d p).eval₂ (evalRingHom (w*x)) (w^2*η)=0
    rw [←normalized_weighted_gate_eval d (w*x) (w^2*η) p h₀ h₁,xread,yread]
    exact root
  change z=0
  calc
    z=(d*w)^2*z := by rw [dw,one_pow,one_mul]
    _=w^2*(d^2*z) := by ring
    _=0 := by rw [z0,mul_zero]

theorem weighted_puncture_dvd_iff (d w η x : R) (inverse : w*d=1) (n : ℕ) :
    (w^2*η)^n∣x ↔ η^n∣x := by
  have dw : d*w=1 := by rw [mul_comm,inverse]
  have r : d^2*(w^2*η)=η := by rw [←mul_assoc,←mul_pow,dw,one_pow,one_mul]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨(w^2)^n*q,?_⟩
    rw [hq,mul_pow]
    ring
  · rintro ⟨q,hq⟩
    refine ⟨(d^2)^n*q,?_⟩
    calc
      _=η^n*q := hq
      _=(d^2*(w^2*η))^n*q := congrArg (fun y : R=>y^n*q) r.symm
      _=_ := by rw [mul_pow];ring

end RKResearch.Certified.ValuationFiniteJet
