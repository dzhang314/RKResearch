module

public import SDIRKSevenAALiteralPencil
public import SDIRKSevenHermiteContacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Actual strict SDIRK order seven to the A/A finite obstruction -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The same integer-profile Legendre determinant contact used in the
symmetric exact arithmetic. No profile independence is a premise. -/
def aaProjectionD (z u v : K) : K :=
  certificateD 0 z u v * certificateD 1 z v u +
    certificateD 1 z u v * certificateD 0 z v u

/-- Arithmetic entrance for the generic A/A contact. Only the fixed
integer denominators and the six displayed physical bank reads
will be needed for the nine rows. No middle clocks occur here. -/
structure AAAlgebraicPoint (z u v : K) : Prop where
  z0 : z ≠ 0
  u0 : u ≠ 0
  v0 : v ≠ 0
  u1 : u ≠ 1
  u2 : u ≠ 2
  v1 : v ≠ 1
  v2 : v ≠ 2
  normalizerF : arithmeticH u 1≠0
  normalizerR : arithmeticH v 1≠0
  seedF : ∀ i, aaBankSeed u i≠0
  seedR : ∀ i, aaBankSeed v i≠0
  Q : 5040*causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0
  reduced : reducedCubic z u v=0
  P₀ : legacyCubicContact z u v=0
  D : aaProjectionD z u v=0

/-- Exact arithmetic should furnish any triple of independent rows
among the nine. The scalar interface does not mention a method,
a real reduction map, or a possible value of the terminal scale. -/
def AAFinitePencilCertificate (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ z u v : K, AAAlgebraicPoint z u v →
    ∃ a b c : Fin 3 × Fin 3,
      det3Vec (aaMinorCoeffs z u v a) (aaMinorCoeffs z u v b) (aaMinorCoeffs z u v c) ≠ 0

private theorem aa_no_minor_vector_of_arithmetic (result : AAFinitePencilCertificate K)
    {z u v σ : K} (point : AAAlgebraicPoint z u v)
    (rows : ∀ i, aaQuadraticValue (aaMinorCoeffs z u v i) σ=0) : False := by
  obtain ⟨a,b,c,h⟩ := result z u v point
  exact h (aa_three_rows_det_zero _ _ _ σ (rows a) (rows b) (rows c))

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

set_option maxHeartbeats 3500000 in
/-- The original tableau, not its reverse, supplies the Hermite
contacts and all nine paid coefficient-row equations. The all-live
and four interior-seed guards are explicit, as are spacings one and
two deferred to independent arithmetic. -/
theorem actual_AA_coefficient_rows
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    AAAlgebraicPoint z u v ∧
      ∀ i, aaQuadraticValue (aaMinorCoeffs z u v i) (endScale z A)=0 := by
  intro z u v
  have face := actual_arithmetic_face_of_visible_taps ho ha hd hγ vis hf hr
  have hn (i : Fin 8) : A i i ≠ 0 := hd i ▸ hγ
  have F0 : seed z A 0≠0 := by
    rw [seed_scale]
    change (γ⁻¹)^2*SDIRKSix.seed A 0≠0
    rw [seed₀ ha hd]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hγ)) (pow_ne_zero 2 hγ)
  have R7 := actual_endScale_nonzero ho ha hd hγ (hb 0)
  have gf (i : Fin 3) : seed z A (frontStage i)≠0 := by
    fin_cases i
    exacts [F0,f1,f2]
  have gr (i : Fin 3) : seed z A (rearStage i)≠0 := by
    fin_cases i
    exacts [R7,r6,r5]
  let bank := literalBanks_of_arithmetic u v face.u_ne face.v_ne face.frontClock face.rearClock gf gr
  have sbF (i : Fin 3) : aaBankSeed u i≠0 := by
    rw [show aaBankSeed u i=seed z A (frontStage i) from (face.frontRead.seed_eq face.u_ne i).symm]
    exact gf i
  have sbR (i : Fin 3) : aaBankSeed v i≠0 := by
    rw [show aaBankSeed v i=(endScale z A)⁻¹*seed z A (rearStage i) from (face.rearRead.seed_eq face.v_ne i).symm]
    exact mul_ne_zero (inv_ne_zero R7) (gr i)
  obtain ⟨hQ,hrC,hP⟩ := actual_AA_hermite_contact ho ha hd hγ (hb 5) hf hr u1 u2 v1 v2
  have hD : aaProjectionD z u v=0 :=
    actual_certificate_projection_zero ho ha hn hb bank face
  refine ⟨⟨inv_ne_zero hγ,face.u_ne,face.v_ne,u1,u2,v1,v2,
    face.frontRead.normalizer_ne_zero face.u_ne,face.rearRead.normalizer_ne_zero face.v_ne,
    sbF,sbR,hQ,hrC,hP,hD⟩,?_⟩
  intro key
  rw [aaMinorCoeffs_eval,←actual_aa_pencil bank face]
  exact actual_pencil_minors_zero ho ha hn hb bank _ _ _ _

/-- The structural theorem needs only the exact finite rank certificate.
It does not import a numerical or compiler-based proof of that input. -/
theorem no_actual_guarded_AA_of_finite_pencil
    (certificate : AAFinitePencilCertificate K)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False := by
  obtain ⟨point,rows⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2
  exact aa_no_minor_vector_of_arithmetic certificate point rows

#print axioms actual_AA_coefficient_rows
#print axioms no_actual_guarded_AA_of_finite_pencil

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
