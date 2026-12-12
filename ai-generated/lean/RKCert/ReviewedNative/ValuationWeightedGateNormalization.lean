module

public import RKCert.ReviewedNative.ValuationBivariateSecondHasse
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

@[expose] public section

/-! Weight the diagonal displacement by d and the puncture by
d^2. The normalized formal gate is defined by exact X-shifts,
not by division by d, and its constant diagonal derivative is one. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def weightedInnerGate (d : R) : R[X]→+*(R[X])[X] :=
  (C : R[X]→+*(R[X])[X]).comp (compRingHom (C d*X))

noncomputable def weightedRearGate (d : R) : (R[X])[X] :=
  C (C (d^2))*X

noncomputable def weightedGate (d : R) (p : BiPoly R) : BiPoly R :=
  p.eval₂ (weightedInnerGate d) (weightedRearGate d)

noncomputable def normalizedWeightedGate (d : R) (p : BiPoly R) : BiPoly R :=
  C ((X:R[X])+X^2*((p.coeff 0).divX.divX.comp (C d*X)))+
    X*(p.divX.eval₂ (weightedInnerGate d) (weightedRearGate d))

private theorem inner_twice_cut (p : R[X]) :
    p=C (p.coeff 0)+C (p.coeff 1)*X+X^2*p.divX.divX := by
  have h : p.divX=X*p.divX.divX+C (p.coeff 1) := by
    simpa [coeff_divX] using (X_mul_divX_add p.divX).symm
  calc
    _=X*p.divX+C (p.coeff 0) := (X_mul_divX_add p).symm
    _=X*(X*p.divX.divX+C (p.coeff 1))+C (p.coeff 0) :=
      congrArg (fun q : R[X]=>X*q+C (p.coeff 0)) h
    _=_ := by ring

private theorem weighted_inner_gate_cut (d : R) (q : R[X])
    (h₀ : q.coeff 0=0) (h₁ : q.coeff 1=d) :
    weightedInnerGate d q=
      C (C (d^2)*((X:R[X])+X^2*(q.divX.divX.comp (C d*X)))) := by
  have eq:=inner_twice_cut q
  rw [h₀,h₁,C_0,zero_add] at eq
  let f : R[X]→+*R[X]:=compRingHom (C d*X)
  have inner : f q=C (d^2)*((X:R[X])+X^2*(q.divX.divX.comp (C d*X))) := by
    calc
      _=f (C d*X+X^2*q.divX.divX) := congrArg f eq
      _=_ := by
        simp only [map_add,map_mul,map_pow,f,coe_compRingHom_apply,C_comp,X_comp]
        ring
  exact congrArg (C : R[X]→+*(R[X])[X]) inner

/-- Polynomial identity F(dX,d²Y)=d² F̃(X,Y), even when d is
not known to be a unit. The two paid coefficients are literal. -/
theorem weighted_gate_normalization (d : R) (p : BiPoly R)
    (h₀ : mixedCoeff p 0 0=0) (h₁ : mixedCoeff p 1 0=d) :
    weightedGate d p=C (C (d^2))*normalizedWeightedGate d p := by
  let f:=weightedInnerGate d
  let y:=weightedRearGate d
  have hq : f (p.coeff 0)=
      C (C (d^2)*((X:R[X])+X^2*((p.coeff 0).divX.divX.comp (C d*X)))) :=
    weighted_inner_gate_cut d (p.coeff 0) h₀ h₁
  have cut : p.eval₂ f y=y*p.divX.eval₂ f y+f (p.coeff 0) := by
    calc
      _=(X*p.divX+C (p.coeff 0)).eval₂ f y :=
        congrArg (fun q : BiPoly R=>q.eval₂ f y) (X_mul_divX_add p).symm
      _=_ := by rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
  change p.eval₂ f y=_
  rw [cut,hq,map_mul]
  change (C (C (d^2))*X)*p.divX.eval₂ f y+
    C (C (d^2))*C ((X:R[X])+X^2*((p.coeff 0).divX.divX.comp (C d*X)))=
      C (C (d^2))*(C ((X:R[X])+X^2*((p.coeff 0).divX.divX.comp (C d*X)))+
        X*p.divX.eval₂ f y)
  ring

theorem normalized_weighted_gate_initial (d : R) (p : BiPoly R) :
    mixedCoeff (normalizedWeightedGate d p) 0 0=0 ∧
      mixedCoeff (normalizedWeightedGate d p) 1 0=1 := by
  have h : (normalizedWeightedGate d p).coeff 0=
      (X:R[X])+X^2*((p.coeff 0).divX.divX.comp (C d*X)) := by
    simp only [normalizedWeightedGate,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  let A:=(p.coeff 0).divX.divX.comp (C d*X)
  have z₀ : ((X:R[X])^2*A).coeff 0=0 := by
    rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (2:ℕ)≤0)]
  have z₁ : ((X:R[X])^2*A).coeff 1=0 := by
    rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (2:ℕ)≤1)]
  change ((normalizedWeightedGate d p).coeff 0).coeff 0=0 ∧
    ((normalizedWeightedGate d p).coeff 0).coeff 1=1
  rw [h]
  change ((X:R[X])+X^2*A).coeff 0=0 ∧ ((X:R[X])+X^2*A).coeff 1=1
  simp only [coeff_add,coeff_X_zero,coeff_X_one,z₀,z₁,add_zero,eq_self,and_self]

end RKResearch.Certified.ValuationFiniteJet
