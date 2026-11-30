module
public import SDIRKSevenThirdSeedRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Fraction-free mixed bank ratio, comparing the first two live
physical seeds on the zero-third side to the opposite profile. -/
def thirdSeedRankRatio (z u v : K) : K :=
  arithmeticH v (z-1-u)-arithmeticKappa u*arithmeticH v (z-1)

structure AAMissingThirdContact (z u v : K) : Prop where
  firstCubic : thirdSeedCubic u=0
  q : causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0
  either : thirdSeedRankRatio z u v=0 ∨ thirdSeedCubic v=0

private def qEval (x : K) (q : Fin 3→K) : K := ∑ i : Fin 3,x^i.val*q i

private lemma eval_front_at (x t : K) :
    qEval x (arithFront t)=arithmeticH t x/arithmeticH t 1 :=
  eval_arithFront t (fun _ : Fin 3=>x) 0

private lemma eval_rear_at (x z t s : K) :
    qEval x (s • arithRear z t)=s*(arithmeticH t (z-x)/arithmeticH t 1) := by
  change quadraticEval (fun _ : Fin 3=>x) (s • arithRear z t) 0=_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,eval_arithRear]

private lemma affine_three_injective {x : Fin 3→K} {a d : K} (hn : d≠0)
    (e : ∀ i,x i=a+(i.val:K)*d) : Function.Injective x := by
  intro i j h
  rw [e,e] at h
  apply Fin.ext
  exact Nat.cast_injective (mul_right_cancel₀ hn (add_left_cancel h))

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

omit [CharZero K] in
private theorem common_matches_arith_bank {z : K}
    {p : Fin 3→Fin 8} {q r : Fin 3→K}
    (inj : Function.Injective (bankClock z A p))
    (live : ∀ i,seed z A (p i)≠0)
    (co : ∀ i,seed z A i≠0 → seed z A i=qEval (clock z A i) q)
    (samples : ∀ j,seed z A (p j)=qEval (clock z A (p j)) r) :
    q=r := by
  apply quadraticEval_injective _ inj
  funext i
  change qEval (clock z A (p i)) q=qEval (clock z A (p i)) r
  exact (co (p i) (live i)).symm.trans (samples i)

/-- Original HasOrder yields the literal all-live A/A missing-seed
contact in either orientation. The geometric assertion is native;
no resultant arithmetic or compiled evidence is used here. -/
theorem actual_AA_missing_third_contacts (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    (seed z A 2=0 → AAMissingThirdContact z u v) ∧
      (seed z A 5=0 → AAMissingThirdContact z v u) := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let s := endScale z A
  change (seed z A 2=0 → AAMissingThirdContact z u v) ∧
    (seed z A 5=0 → AAMissingThirdContact z v u)
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  have vis := actual_visible_of_first_weight ha hd hγ (hb 0)
  have face := actual_arithmetic_face_of_visible_taps ho ha hd hγ vis hf hr
  obtain ⟨kf,kr⟩ := actual_AA_kappa_guards ho ha hd hγ vis hb hf hr
  have seed0 : seed z A 0=1 := face.frontRead.seed0
  have f0 : seed z A 0≠0 := by rw [seed0]; exact one_ne_zero
  have seed1 : seed z A 1=arithmeticKappa u := face.frontRead.seed1
  have f1 : seed z A 1≠0 := fun e=>kf (seed1.symm.trans e)
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have r0 : seed z A 7≠0 := by
    rw [seed_scale]
    change z^2*SDIRKSix.seed A 7≠0
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hγ)) g7
  have sn : s≠0 := r0
  have sr0 : seed z A 7=s := rfl
  have revRead : s⁻¹*seed z A 6=arithmeticKappa v := face.rearRead.seed1
  have seed6 : seed z A 6=s*arithmeticKappa v := by
    rw [←revRead,←mul_assoc,mul_inv_cancel₀ sn,one_mul]
  have r1 : seed z A 6≠0 := by rw [seed6]; exact mul_ne_zero sn kr
  have cof : Function.Injective (bankClock z A frontStage) :=
    affine_three_injective face.u_ne face.frontClock
  have cor : Function.Injective (bankClock z A rearStage) :=
    affine_three_injective (neg_ne_zero.mpr face.v_ne) (fun i=>by
      change clock z A (rearStage i)=z-1+(i.val:K)*(-v)
      rw [face.rearClock]
      ring)
  have head (i : Fin 3) :
      seed z A (frontStage i)=qEval (clock z A (frontStage i)) (arithFront u) := by
    rw [eval_front_at,face.frontClock]
    exact face.frontRead.seed_eq face.u_ne i
  have rear (i : Fin 3) :
      seed z A (rearStage i)=qEval (clock z A (rearStage i)) (s • arithRear z v) := by
    have e := face.rearRead.seed_eq face.v_ne i
    change s⁻¹*seed z A (rearStage i)=arithmeticH v (1+(i.val:K)*v)/arithmeticH v 1 at e
    rw [eval_rear_at,face.rearClock,
      show z-(z-1-(i.val:K)*v)=1+(i.val:K)*v by ring,←e,
      ←mul_assoc,mul_inv_cancel₀ sn,one_mul]
  have q := (actual_causal_QP ho ha hd hγ true true hf ⟨hb 5,hr⟩).1
  change causalQ z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 at q
  simp only [A_causal_coeffs] at q
  have qrev := (causal_reflection z (arithmeticCoeffs u) (arithmeticCoeffs v)).Q.trans q
  have frontCubic (h : seed z A 2=0) : thirdSeedCubic u=0 :=
    face.frontRead.third_zero_cubic kf h
  have rearCubic (h : seed z A 5=0) : thirdSeedCubic v=0 :=
    face.rearRead.third_zero_cubic kr (by change s⁻¹*seed z A 5=0; rw [h,mul_zero])
  constructor
  · intro z2
    refine ⟨frontCubic z2,q,?_⟩
    by_cases z5 : seed z A 5=0
    · exact Or.inr (rearCubic z5)
    · left
      have rl (i : Fin 3) : seed z A (rearStage i)≠0 := by
        fin_cases i
        · exact r0
        · exact r1
        · exact z5
      obtain ⟨p,ok⟩ := actual_common_quadratic_of_zero_seed ho ha hn hb (inv_ne_zero hγ) z2 rearStage cor rl
      change ∀ i,seed z A i≠0 → seed z A i=qEval (clock z A i) p at ok
      have ep := common_matches_arith_bank cor rl ok rear
      have h0 := ok 0 f0
      have h1 := ok 1 f1
      rw [ep,eval_rear_at,front_bank_clock₀ ha hd hγ,seed0] at h0
      rw [ep,eval_rear_at,front_bank_clock₁ ha hd hγ,seed1,
        show z-(1+u)=z-1-u by ring] at h1
      have hv := face.rearRead.normalizer_ne_zero face.v_ne
      rw [←mul_div_assoc] at h0 h1
      have c0 : arithmeticH v 1=s*arithmeticH v (z-1) := by
        simpa only [one_mul] using (eq_div_iff hv).mp h0
      have c1 : arithmeticKappa u*arithmeticH v 1=s*arithmeticH v (z-1-u) :=
        (eq_div_iff hv).mp h1
      have cut : s*thirdSeedRankRatio z u v=0 := by
        unfold thirdSeedRankRatio
        linear_combination arithmeticKappa u*c0-c1
      exact (mul_eq_zero.mp cut).resolve_left sn
  · intro z5
    refine ⟨rearCubic z5,qrev,?_⟩
    by_cases z2 : seed z A 2=0
    · exact Or.inr (frontCubic z2)
    · left
      have fl (i : Fin 3) : seed z A (frontStage i)≠0 := by
        fin_cases i
        · exact f0
        · exact f1
        · exact z2
      obtain ⟨p,ok⟩ := actual_common_quadratic_of_zero_seed ho ha hn hb (inv_ne_zero hγ) z5 frontStage cof fl
      change ∀ i,seed z A i≠0 → seed z A i=qEval (clock z A i) p at ok
      have ep := common_matches_arith_bank cof fl ok head
      have h7 := ok 7 r0
      have h6 := ok 6 r1
      have x7 : clock z A 7=z-1 := by
        simpa [rearStage,frontStage] using face.rearClock 0
      have x6 : clock z A 6=z-1-v := by
        simpa [rearStage,frontStage] using face.rearClock 1
      rw [ep,eval_front_at,x7,sr0] at h7
      rw [ep,eval_front_at,x6,seed6] at h6
      have hu := face.frontRead.normalizer_ne_zero face.u_ne
      have c7 := (eq_div_iff hu).mp h7
      have c6 := (eq_div_iff hu).mp h6
      unfold thirdSeedRankRatio
      linear_combination arithmeticKappa v*c7-c6

#print axioms actual_AA_missing_third_contacts
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
