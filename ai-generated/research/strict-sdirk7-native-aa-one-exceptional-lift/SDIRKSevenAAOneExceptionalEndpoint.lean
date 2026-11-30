module
public import SDIRKSevenAAOneExceptionalLift
public import SDIRKSevenAACornerScalar
public import SDIRKSevenThirdResidueEndpoint
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

noncomputable section
variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Literal all-live A/A pencil, regardless of either first spacing.
The seed replays eliminate only the two genuine third-row guards. -/
theorem actual_all_live_AA_visible_contact_of_seed_replays
    (p : thirdPrimaryPassed=true) (r : thirdResiduePassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    AAVisiblePencilContact γ⁻¹ (frontFirstGap γ A) (rearFirstGap γ A) := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  have vis := actual_visible_of_first_weight ha hd hγ (hb 0)
  have face := actual_arithmetic_face_of_visible_taps ho ha hd hγ vis hf hr
  obtain ⟨f1,r6⟩ := actual_AA_second_seed_guards ho ha hd hγ vis hb hf hr
  obtain ⟨f2,r5⟩ := actual_all_live_AA_third_seed_guards p r ho ha hd hγ hb hf hr
  have f0 : seed z A 0≠0 := by
    rw [seed_scale]
    change (γ⁻¹)^2*SDIRKSix.seed A 0≠0
    rw [SDIRKSeven.seed₀ ha hd]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hγ)) (pow_ne_zero 2 hγ)
  have r7 := actual_endScale_nonzero ho ha hd hγ (hb 0)
  have gf (i : Fin 3) : seed z A (frontStage i)≠0 := by
    fin_cases i
    exacts [f0,f1,f2]
  have gr (i : Fin 3) : seed z A (rearStage i)≠0 := by
    fin_cases i
    exacts [r7,r6,r5]
  apply actual_aa_visible_contact_of_bank_seeds ho ha hd hγ hb hf hr
  · intro i
    rw [show aaBankSeed u i=seed z A (frontStage i) from (face.frontRead.seed_eq face.u_ne i).symm]
    exact gf i
  · intro i
    rw [show aaBankSeed v i=(endScale z A)⁻¹*seed z A (rearStage i) from
      (face.rearRead.seed_eq face.v_ne i).symm]
    exact mul_ne_zero (inv_ne_zero r7) (gr i)

/-- Complete spacing dispatcher for the all-live A/A chart. Both
physical near taps are actual hypotheses; this is not yet a statement
for zero taps, zero weights or arbitrary width-eight tableaux. -/
theorem actual_all_live_AA_no_order_of_all_spacing_replays
    (s : AAJointSReplays) (t : AAWholeFiberReplays)
    (p : thirdPrimaryPassed=true) (r : thirdResiduePassed=true)
    (e : ∀ two : Bool, exceptionProjectionPassed (exceptionExact two)=true)
    (f : ∀ two : Bool, exceptionResiduePassed two=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) : False := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  have g : AAVisiblePencilContact z u v :=
    actual_all_live_AA_visible_contact_of_seed_replays p r ho ha hd hγ hb hf hr
  have front (two : Bool) (a : u=excGap two) (h1 : v≠1) (h2 : v≠2) : False := by
    have hg : AAVisiblePencilContact z (excU two false v) (excV two false v) := by
      simpa only [excU,excV,Bool.false_eq_true,↓reduceIte,←a] using g
    exact no_AA_one_exceptional_of_replays (e two) (f two) (oneExceptionPoint_of_visible hg h1 h2)
  have rear (two : Bool) (a : v=excGap two) (h1 : u≠1) (h2 : u≠2) : False := by
    have hg : AAVisiblePencilContact z (excU two true u) (excV two true u) := by
      simpa only [excU,excV,↓reduceIte,←a] using g
    exact no_AA_one_exceptional_of_replays (e two) (f two) (oneExceptionPoint_of_visible hg h1 h2)
  by_cases U : u=1 ∨ u=2 <;> by_cases V : v=1 ∨ v=2
  · exact no_AA_both_exceptional_contact g U V
  · have h1 : v≠1 := fun h=>V (Or.inl h)
    have h2 : v≠2 := fun h=>V (Or.inr h)
    rcases U with a|a
    · exact front false a h1 h2
    · exact front true a h1 h2
  · have h1 : u≠1 := fun h=>U (Or.inl h)
    have h2 : u≠2 := fun h=>U (Or.inr h)
    rcases V with a|a
    · exact rear false a h1 h2
    · exact rear true a h1 h2
  · exact actual_all_live_AA_no_order_of_nonexceptional_replays s t p r ho ha hd hγ hb hf hr
      (fun h=>U (Or.inl h)) (fun h=>U (Or.inr h)) (fun h=>V (Or.inl h)) (fun h=>V (Or.inr h))

#print axioms actual_all_live_AA_visible_contact_of_seed_replays
#print axioms actual_all_live_AA_no_order_of_all_spacing_replays

end
end RKResearch.Certified.MixedResidue.AAFour
end
