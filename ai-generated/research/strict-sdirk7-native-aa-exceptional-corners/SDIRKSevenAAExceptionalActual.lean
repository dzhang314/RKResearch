module
public import SDIRKSevenAAKappaZero
public import SDIRKSevenAAFiniteContact
public import SDIRKSevenAAQuadraticNorm
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The genuine raw determinant and pencil reads, with no condition
excluding a spacing of either one or two. -/
structure AAVisiblePencilContact (z u v : K) : Prop where
  z0 : z≠0
  u0 : u≠0
  v0 : v≠0
  kappaU : arithmeticKappa u≠0
  kappaV : arithmeticKappa v≠0
  dU : arithmeticD u≠0
  dV : arithmeticD v≠0
  seedU : ∀ i, aaBankSeed u i≠0
  seedV : ∀ i, aaBankSeed v i≠0
  q : causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0
  rawD : aaRawProjection z u v=0
  rows : ∃ σ : K, σ≠0 ∧ ∀ i, aaQuadraticValue (aaMinorCoeffs z u v i) σ=0

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- The literal geometry does not need nonexceptional Hermite factors:
if nonzero scalar bank reads are paid, the same actual polynomial
equations and nine rows follow at every arithmetic spacing. -/
theorem actual_aa_visible_contact_of_bank_seeds
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (sf : ∀ i, aaBankSeed (frontFirstGap γ A) i≠0)
    (sr : ∀ i, aaBankSeed (rearFirstGap γ A) i≠0) :
    AAVisiblePencilContact γ⁻¹ (frontFirstGap γ A) (rearFirstGap γ A) := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let s := endScale z A
  have vis := actual_visible_of_first_weight ha hd hγ (hb 0)
  have face := actual_arithmetic_face_of_visible_taps ho ha hd hγ vis hf hr
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  obtain ⟨ku,kv⟩ := actual_AA_kappa_guards ho ha hd hγ vis hb hf hr
  have sn : s≠0 := actual_endScale_nonzero ho ha hd hγ (hb 0)
  have gf (i : Fin 3) : seed z A (frontStage i)≠0 := by
    have e : seed z A (frontStage i)=aaBankSeed u i := face.frontRead.seed_eq face.u_ne i
    rw [e]
    exact sf i
  have gr (i : Fin 3) : seed z A (rearStage i)≠0 := by
    intro e
    have q : s⁻¹*seed z A (rearStage i)=aaBankSeed v i := face.rearRead.seed_eq face.v_ne i
    rw [e,mul_zero] at q
    exact sr i q.symm
  let bank := literalBanks_of_arithmetic u v face.u_ne face.v_ne
    face.frontClock face.rearClock gf gr
  have q := (actual_causal_QP ho ha hd hγ true true hf ⟨hb 5,hr⟩).1
  change causalQ z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 at q
  simp only [A_causal_coeffs] at q
  have d := actual_certificate_projection_zero ho ha hn hb bank face
  have d0 : aaRawProjection z u v=0 := (aaRawProjection_eq z u v).trans d
  refine ⟨inv_ne_zero hγ,face.u_ne,face.v_ne,ku,kv,
    arithmeticD_ne_zero u _ face.u_ne face.frontRead.tapLaw,
    arithmeticD_ne_zero v _ face.v_ne face.rearRead.tapLaw,sf,sr,q,d0, s,sn,?_⟩
  intro i
  rw [aaMinorCoeffs_eval,←actual_aa_pencil bank face]
  exact actual_pencil_minors_zero ho ha hn hb bank _ _ _ _

#print axioms actual_aa_visible_contact_of_bank_seeds

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
