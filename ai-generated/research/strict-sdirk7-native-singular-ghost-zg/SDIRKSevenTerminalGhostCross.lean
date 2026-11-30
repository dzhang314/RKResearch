module
public import SDIRKSevenTerminalGhostRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded SDIRKSix
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

def ghostCausalCoeffs (v : K) : Fin 3→K := causalCoeffs v 0 1

theorem actual_terminal_ghost_lift_clears (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5=0) :
    clearsRear 5 (Op.evalAdj A (borderLift true γ⁻¹ (rearFirstGap γ A) 0 1) b) := by
  intro i hi
  rw [rear_lift_apply,zero_mul,one_mul,zero_add]
  have k : i=5 ∨ i=6 ∨ i=7 := by
    have e : i.val=5 ∨ i.val=6 ∨ i.val=7 := by have := i.isLt; omega
    rcases e with l|l|l
    exacts [Or.inl (Fin.ext l),Or.inr (Or.inl (Fin.ext l)),Or.inr (Or.inr (Fin.ext l))]
  rcases k with rfl|rfl|rfl
  · rw [b5,mul_zero]
  · rw [rear_bank_clock₁ ho ha hd hγ,sub_self,mul_zero,zero_mul]
  · rw [rear_bank_clock₀ ho ha hd hγ,sub_self,zero_mul,zero_mul]

/-- Four paid original-order contacts with right lifted profile
(Y−1)(Y−1−v). Its actual zero at physical slot 5 is from b₅=0,
not a ghost normalization. -/
theorem actual_terminal_ghost_contacts (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5=0)
    (af : Bool) (hf : FrontTapGuard γ A af) :
    ScalarCrossContacts γ⁻¹ (clock γ⁻¹ A 3) (clock γ⁻¹ A 4)
      (causalPhaseCoeffs (frontFirstGap γ A) af) (ghostCausalCoeffs (rearFirstGap γ A)) := by
  let z := γ⁻¹
  let a := clock z A 3
  let c := clock z A 4
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let H := causalPhaseCoeffs u af
  let G := ghostCausalCoeffs v
  have e (mf mr : Bool) : crossingValue z a c H G mf mr=0 := by
    have p := actual_four_supported_expectations ho ha hd hγ
      (phaseLift false af z u) (borderLift true z v 0 1)
      (le_of_eq (height_phaseLift false af z u)) (le_of_eq (height_borderLift true z v 0 1))
      (actual_front_lift_clears ho ha hd hγ af hf) (actual_terminal_ghost_lift_clears ho ha hd hγ b5) mf mr
    unfold phaseLift at p
    rw [crossing_word_beta] at p
    exact p
  refine ⟨e false false,sub_eq_zero.mp (e true false),?_,e true true⟩
  have r := e false true
  change z*causalM z H G-c*betaCross z (causalAdvance H) G 0=0 at r
  rw [beta_primitive_transfer] at r
  exact sub_eq_zero.mp r

#print axioms actual_terminal_ghost_lift_clears
#print axioms actual_terminal_ghost_contacts
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
