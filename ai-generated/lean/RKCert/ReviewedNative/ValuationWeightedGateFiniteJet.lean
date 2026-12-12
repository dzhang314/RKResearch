module

public import RKCert.ReviewedNative.ValuationWeightedGateAtPoint
public import RKCert.ReviewedNative.ValuationMonicBivariateJet

@[expose] public section

/-! A certified finite jet of the weighted gate approximates the
original actual displacement in the same local ring. The named
inverse occurs only in specializing the rescaled puncture. -/
namespace RKResearch.Certified.ValuationFiniteJet
open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def weightedGateA (d : R) (p : BiPoly R) : R[X] :=
  (p.coeff 0).divX.divX.comp (C d*X)

noncomputable def weightedGateB (d : R) (p : BiPoly R) : BiPoly R :=
  p.divX.eval₂ (weightedInnerGate d) (weightedRearGate d)

noncomputable def normalizedWeightedJet (d : R) (p : BiPoly R) (n : ℕ) : R[X] :=
  monicBivariateJet (weightedGateA d p) (weightedGateB d p) n

theorem normalized_weighted_curve_shape (d : R) (p : BiPoly R) (z : R[X]) :
    (normalizedWeightedGate d p).eval₂ (compRingHom z) X=
      monicBivariateCurve (weightedGateA d p) (weightedGateB d p) z := by
  simp only [normalizedWeightedGate,monicBivariateCurve,weightedGateA,weightedGateB,
    eval₂_add,eval₂_mul,eval₂_C,eval₂_X,map_add,map_mul,map_pow,
    X_comp,coe_compRingHom_apply]
  rw [← C_pow, eval₂_C, map_pow, coe_compRingHom_apply, X_comp]

theorem normalized_weighted_formal_prefix (d : R) (p : BiPoly R) (n : ℕ) :
    (X:R[X])^(n+1)∣(normalizedWeightedGate d p).eval₂
      (compRingHom (normalizedWeightedJet d p n)) X := by
  rw [normalized_weighted_curve_shape]
  exact monic_bivariate_jet_dvd (weightedGateA d p) (weightedGateB d p) n

private theorem specialize_outer (E : BiPoly R) (s z : R) :
    (E.eval (C s)).eval z=E.eval₂ (evalRingHom z) s := by
  change (evalRingHom z) (E.eval₂ (RingHom.id (R[X])) (C s))=_
  rw [hom_eval₂,RingHom.comp_id,coe_evalRingHom,eval_C]

private theorem specialize_curve (E : BiPoly R) (Z : R[X]) (s : R) :
    (E.eval₂ (compRingHom Z) X).eval s=E.eval₂ (evalRingHom (Z.eval s)) s := by
  let f:=evalRingHom s
  have eq : f.comp (compRingHom Z)=evalRingHom (Z.eval s) := by
    apply RingHom.ext
    intro p
    simp only [f,RingHom.comp_apply,coe_evalRingHom,coe_compRingHom_apply,eval_comp]
  change f (E.eval₂ (compRingHom Z) X)=_
  have hx : f (X:R[X])=s := eval_X
  rw [hom_eval₂,eq,hx]

private theorem specialize_small_reduction {S : Type*} [CommRing S]
    (ρ : R→+*S) (E : BiPoly R) (s : R) (small : ρ s=0) :
    (E.eval (C s)).map ρ=(E.coeff 0).map ρ := by
  change (mapRingHom ρ) (E.eval₂ (RingHom.id (R[X])) (C s))=_
  rw [hom_eval₂,RingHom.comp_id,coe_mapRingHom,map_C,small,C_0,eval₂_at_zero]
  rfl

/-- Here x is the actual displacement from the exact base lift,
not a formal diagonal or a freely chosen coefficient. -/
theorem normalized_weighted_jet_close [IsLocalRing R] (p : BiPoly R) (d w x η : R) (n : ℕ)
    (h₀ : mixedCoeff p 0 0=0) (h₁ : mixedCoeff p 1 0=d) (inverse : w*d=1)
    (root : p.eval₂ (evalRingHom x) η=0)
    (xSmall : IsLocalRing.residue R x=0) (ηSmall : IsLocalRing.residue R η=0) :
    η^(n+1)∣x-d*(normalizedWeightedJet d p n).eval (w^2*η) := by
  let ρ:=IsLocalRing.residue R
  let τ:=w^2*η
  let E:=normalizedWeightedGate d p
  let Z:=normalizedWeightedJet d p n
  let S:=E.eval (C τ)
  let v:=Z.eval τ
  have τsmall : ρ τ=0 := by
    change IsLocalRing.residue R (w^2*η)=0
    rw [map_mul,ηSmall,mul_zero]
  have zv : Z.coeff 0=0 := (monic_bivariate_jet_prefix (weightedGateA d p) (weightedGateB d p) n).1
  have vsmall : ρ v=0 := by
    change ρ (Z.eval τ)=0
    rw [←eval_map_apply,τsmall,←coeff_zero_eq_eval_zero,coeff_map,zv,map_zero]
  have same : ρ (w*x)=ρ v := by rw [map_mul,xSmall,mul_zero,vsmall]
  have init : (E.coeff 0).coeff 1=1 := (normalized_weighted_gate_initial d p).2
  have ds : ρ (S.derivative.eval v)=1 := by
    rw [←eval_map_apply,←derivative_map,vsmall,specialize_small_reduction ρ E τ τsmall,
      ←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,coeff_map,init,map_one]
    simp
  have simple : ρ (S.derivative.eval v)≠0 := by rw [ds];exact one_ne_zero
  have act : S.eval (w*x)=0 := by
    change (E.eval (C τ)).eval (w*x)=0
    rw [specialize_outer]
    exact normalized_weighted_gate_at_root d w x η p h₀ h₁ inverse root
  have jet : τ^(n+1)∣S.eval v := by
    have hm:=map_dvd (evalRingHom τ) (normalized_weighted_formal_prefix d p n)
    change τ^(n+1)∣(E.eval (C τ)).eval (Z.eval τ)
    rw [specialize_outer E τ (Z.eval τ),←specialize_curve E Z τ]
    simpa only [map_pow,coe_evalRingHom,eval_X] using hm
  have close:=implicit_root_close S (w*x) v τ (n+1) same simple act jet
  have hdw : d*w=1 := by rw [mul_comm,inverse]
  have dx : d*(w*x)=x := by rw [←mul_assoc,hdw,one_mul]
  have lifted : τ^(n+1)∣x-d*v := by
    simpa only [mul_sub,dx] using close.mul_left d
  exact (weighted_puncture_dvd_iff d w η _ inverse (n+1)).mp lifted

end RKResearch.Certified.ValuationFiniteJet
