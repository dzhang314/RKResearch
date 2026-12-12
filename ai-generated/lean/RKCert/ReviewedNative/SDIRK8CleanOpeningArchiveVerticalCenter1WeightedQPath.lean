module

public import RKCert.ReviewedNative.ValuationWeightedJetFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawQOrderTwo
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual weighted diagonal polynomial has first coefficient
D²a², with the same D² as its rear parameter. This pins the
quadratic raw cofactor order to the accepted finite implicit jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial _root_.RKResearch.Certified.ValuationFiniteJet
open VerticalCenter1Sparse (centerOneRawReducedQ center_one_raw_reduced_q_first_path_Xsq)
open VerticalCenter2Model (rawGate rawGatePoly)

variable {R : Type*} [CommRing R]

theorem center_one_weighted_raw_q_Xsq [IsDomain R] [CharZero R] (u a : R)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) (n : ℕ) (pos : 0<n) (i : Fin 4) :
    let D:=(rawGatePoly u (1:R)).derivative.eval a
    let Z:=normalizedWeightedJet D (centeredOneRawGate u a) n
    (X:R[X])^2∣centerOneRawReducedQ (C a+C D*Z) (C u) (C (1:R)+C (D^2)*X) i := by
  let D:=(rawGatePoly u (1:R)).derivative.eval a
  let P:=centeredOneRawGate u a
  let Z:=normalizedWeightedJet D P n
  let G:=C a+C D*Z
  let V:=C (1:R)+C (D^2)*X
  have z₀ : Z.coeff 0=0 :=
    (monic_bivariate_jet_prefix (weightedGateA D P) (weightedGateB D P) n).1
  have z₁ : Z.coeff 1=D*a^2 := by
    change (normalizedWeightedJet D (centeredOneRawGate u a) n).coeff 1=_
    rw [normalized_weighted_jet_first _ _ _ pos,centered_one_raw_gate_rear_first,
      center_one_gate_euler_balance a u clean root]
    change -(-(a^2*D))=D*a^2
    ring
  have g₀ : G.coeff 0=a := by
    simp only [G,coeff_add,coeff_C_zero,coeff_C_mul,z₀,mul_zero,add_zero]
  have v₀ : V.coeff 0=1 := by
    simp only [V,coeff_add,coeff_C_zero,coeff_C_mul,coeff_X_zero,mul_zero,add_zero]
  have tan : G.coeff 1=a^2*V.coeff 1 := by
    simp only [G,V,coeff_add,coeff_C_succ,coeff_C_mul,z₁,coeff_X_one,zero_add,mul_one]
    ring
  exact center_one_raw_reduced_q_first_path_Xsq u a G V clean root g₀ v₀ tan i

/-- The evaluated formal gate approximates the embedded actual
diagonal, at the actual (rescaled) rear displacement. -/
theorem center_one_weighted_actual_diagonal_near [IsLocalRing R] (g u v a w : R)
    (literal : rawGate a u (1:R)=0) (actual : rawGate g u v=0)
    (same : IsLocalRing.residue R g=IsLocalRing.residue R a)
    (small : IsLocalRing.residue R (v-1)=0)
    (inverse : w*(rawGatePoly u (1:R)).derivative.eval a=1) (n : ℕ) :
    let D:=(rawGatePoly u (1:R)).derivative.eval a
    let P:=centeredOneRawGate u a
    let τ:=w^2*(v-1)
    let Z:=normalizedWeightedJet D P n
    τ^(n+1)∣g-(a+D*Z.eval τ) := by
  let D:=(rawGatePoly u (1:R)).derivative.eval a
  let P:=centeredOneRawGate u a
  let η:=v-1
  let τ:=w^2*η
  let Z:=normalizedWeightedJet D P n
  have lit : mixedCoeff P 0 0=0 := (centered_one_raw_gate_constant u a).trans literal
  have der : mixedCoeff P 1 0=D := centered_one_raw_gate_first u a
  have live : P.eval₂ (evalRingHom (g-a)) η=0 := by
    change (centeredOneRawGate u a).eval₂ (evalRingHom (g-a)) (v-1)=0
    rw [centered_one_raw_gate_eval,sub_add_cancel,sub_add_cancel]
    exact actual
  have sx : IsLocalRing.residue R (g-a)=0 := by rw [map_sub,same,sub_self]
  obtain ⟨k,hk⟩:=normalized_weighted_jet_close P D w (g-a) η n lit der inverse live sx small
  change τ^(n+1)∣g-(a+D*Z.eval τ)
  apply (weighted_puncture_dvd_iff D w η _ inverse (n+1)).mpr
  refine ⟨k,?_⟩
  change g-a-D*Z.eval τ=η^(n+1)*k at hk
  calc
    _=g-a-D*Z.eval τ := by ring
    _=_ := hk

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
