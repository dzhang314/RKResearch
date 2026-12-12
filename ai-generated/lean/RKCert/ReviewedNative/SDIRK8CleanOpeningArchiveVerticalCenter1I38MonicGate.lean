module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1WeightedQPath
import Mathlib.Tactic.Ring

@[expose] public section

/-! An implicit center-one path fitted directly to the literal
signed gate. Its scale is the actual diagonal derivative D,
not the separately stored historical witness scale. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalCenter1Model
open VerticalCenter1Sparse (exact_clean_center_one_raw_R01_zero_on_cubic)
open VerticalCenter2Model (rawGate rawGateBi rawGatePoly raw_gate_map gateOf)

variable {R : Type*} [CommRing R]

noncomputable def i38MonicScale (a u : R) : R :=
  (rawGatePoly u (1:R)).derivative.eval a

noncomputable def i38MonicDiagonal (a u : R) (n : ℕ) : R[X] :=
  let D:=i38MonicScale a u
  C a+C D*normalizedWeightedJet D (centeredOneRawGate u a) n

noncomputable def i38MonicRear (a u : R) : R[X] :=
  C (1:R)+C ((i38MonicScale a u)^2)*X

private theorem i38_weighted_gate_polynomial_curve (d : R) (p : BiPoly R) (z : R[X]) :
    (weightedGate d p).eval₂ (compRingHom z) X=
      p.eval₂ (compRingHom (C d*z)) (C (d^2)*X) := by
  let e : BiPoly R→+*R[X]:=eval₂RingHom (compRingHom z) X
  have inner : e.comp (weightedInnerGate d)=compRingHom (C d*z) := by
    apply RingHom.ext
    intro t
    simp only [e,RingHom.comp_apply,weightedInnerGate,coe_eval₂RingHom,eval₂_C,coe_compRingHom_apply]
    change (t.comp (C d*X)).comp z=t.comp (C d*z)
    rw [Polynomial.comp_assoc,mul_comp,C_comp,X_comp]
  have rear : e (weightedRearGate d)=C (d^2)*X := by
    change (C (C (d^2))*X).eval₂ (compRingHom z) X=_
    rw [eval₂_mul,eval₂_C,eval₂_X,coe_compRingHom_apply,C_comp]
  change e (p.eval₂ (weightedInnerGate d) (weightedRearGate d))=_
  rw [hom_eval₂,inner,rear]

private theorem i38_centered_gate_polynomial_curve (u a : R) (z y : R[X]) :
    (centeredOneRawGate u a).eval₂ (compRingHom z) y=rawGate (z+C a) (C u) (y+C (1:R)) := by
  have inner : (compRingHom z).comp (taylorAlgHom a).toRingHom=compRingHom (z+C a) := by
    apply RingHom.ext
    intro q
    change (taylor a q).comp z=q.comp (z+C a)
    rw [taylor_apply,Polynomial.comp_assoc,add_comp,X_comp,C_comp]
  have read : (rawGateBi u).eval₂ (compRingHom (z+C a)) (y+C (1:R))=
      rawGate (z+C a) (C u) (y+C (1:R)) := by
    simpa only [rawGateBi,coe_eval₂RingHom,eval₂_C,eval₂_X,coe_compRingHom_apply,X_comp,C_comp] using
      raw_gate_map (eval₂RingHom (compRingHom (z+C a)) (y+C (1:R)))
        (C (X:R[X])) (C (C u)) (X:(R[X])[X])
  rw [centeredOneRawGate,centered,eval₂_map,inner,taylor_apply,eval₂_comp]
  simpa only [eval₂_add,eval₂_X,eval₂_C,coe_compRingHom_apply,C_comp] using read

theorem i38_monic_gate_prefix (a u : R) (n : ℕ) (atCenter : rawGate a u (1:R)=0) :
    (X:R[X])^(n+1)∣rawGate (i38MonicDiagonal a u n) (C u) (i38MonicRear a u) := by
  let D:=i38MonicScale a u
  let P:=centeredOneRawGate u a
  let Z:=normalizedWeightedJet D P n
  have center : mixedCoeff P 0 0=0 := (centered_one_raw_gate_constant u a).trans atCenter
  have deriv : mixedCoeff P 1 0=D := centered_one_raw_gate_first u a
  have read : (weightedGate D P).eval₂ (compRingHom Z) X=
      rawGate (i38MonicDiagonal a u n) (C u) (i38MonicRear a u) := by
    rw [i38_weighted_gate_polynomial_curve]
    change (centeredOneRawGate u a).eval₂ (compRingHom (C D*Z)) (C (D^2)*X)=_
    rw [i38_centered_gate_polynomial_curve]
    change rawGate (C D*Z+C a) (C u) (C (D^2)*X+C (1:R))=
      rawGate (C a+C D*Z) (C u) (C (1:R)+C (D^2)*X)
    rw [add_comm (C D*Z) (C a),add_comm (C (D^2)*X) (C (1:R))]
  rw [←read,weighted_gate_normalization D P center deriv,eval₂_mul,eval₂_C]
  exact (normalized_weighted_formal_prefix D P n).mul_left _

theorem i38_monic_gate_five [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    (X:R[X])^5∣rawGate (i38MonicDiagonal a u 4) (C u) (i38MonicRear a u) := by
  obtain ⟨z₀,z₁⟩:=exact_clean_center_one_raw_R01_zero_on_cubic a u clean root
  have c : rawGate a u (1:R)=0 := by simp only [rawGate,gateOf,z₀,z₁,zero_mul,sub_zero]
  exact i38_monic_gate_prefix a u 4 c

theorem i38_monic_path_initials [IsDomain R] [CharZero R] (a u : R) (n : ℕ)
    (pos : 0<n) (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    (i38MonicDiagonal a u n).coeff 0=a ∧
      (i38MonicDiagonal a u n).coeff 1=a^2*(i38MonicScale a u)^2 ∧
      (i38MonicRear a u).coeff 0=1 ∧
      (i38MonicRear a u).coeff 1=(i38MonicScale a u)^2 := by
  let D:=i38MonicScale a u
  let P:=centeredOneRawGate u a
  let Z:=normalizedWeightedJet D P n
  have z₀ : Z.coeff 0=0 :=
    (monic_bivariate_jet_prefix (weightedGateA D P) (weightedGateB D P) n).1
  have z₁ : Z.coeff 1=D*a^2 := by
    change (normalizedWeightedJet D (centeredOneRawGate u a) n).coeff 1=_
    rw [normalized_weighted_jet_first _ _ _ pos,centered_one_raw_gate_rear_first,
      center_one_gate_euler_balance a u clean root]
    change -(-(a^2*D))=D*a^2
    ring
  change (C a+C D*Z).coeff 0=a ∧ (C a+C D*Z).coeff 1=a^2*D^2 ∧
    (C (1:R)+C (D^2)*X).coeff 0=1 ∧ (C (1:R)+C (D^2)*X).coeff 1=D^2
  refine ⟨?_,?_,?_,?_⟩
  · simp only [coeff_add,coeff_C_zero,coeff_C_mul,z₀,mul_zero,add_zero]
  · simp only [coeff_add,coeff_C_succ,coeff_C_mul,z₁,zero_add]
    ring
  · simp only [coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_zero,mul_zero,add_zero]
  · simp only [coeff_add,coeff_C_succ,coeff_C_mul,coeff_X_one,zero_add,mul_one]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
