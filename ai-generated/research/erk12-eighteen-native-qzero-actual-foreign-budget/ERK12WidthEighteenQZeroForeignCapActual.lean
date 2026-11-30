module
public import ERK12WidthEighteenQZeroRawOpening
public import ERK12WidthEighteenZeroHeadForeignBudget
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Five observed true fixed model clocks pay five different
original raw rows, automatically earning the published
conditional physical two-foreign-mark budget. The set F
uses true reflected clocks, while M uses true original clocks. -/
theorem actual_qzero_five_model_observations_pay_foreign_cap
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K} (pos : 0<r)
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α : K} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M F : Finset K) (five : M.card=5) (roots : ∀ x∈M,originalLobattoClockD x=0)
    (seen : ∀ x∈M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x cut.val)
    (disj : Disjoint F (M.image (fun x=>(1:K)-x)))
    (family : ∀ a∈F,fixedTerminalClockValue (1-a)≠0 ∧
      ¬ ∃ u∈sharpRawAnchoredBalanced A b,∀ i : Fin 18,
        i < cut → reflectedClock A i=a → u i=w i) :
    F.card≤2 := by
  let ref : K → K := fun x=>1-x
  have inj : Function.Injective ref := by
    intro x y e
    change (1:K)-x=1-y at e
    linear_combination -e
  have fiveRef : (M.image ref).card=5 := (Finset.card_image_of_injective M inj).trans five
  have memW : w∈zeroSpace A 5 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [pure]
    exact actual_chain_head_mem (diag (nodes A)) (sharpRawAnchoredBalanced A b) w k
  have cut0 : cut≠0 := by
    intro cc
    obtain ⟨a,am⟩ := Finset.card_pos.mp (by omega : 0<M.card)
    apply seen a am
    rw [cc]
    exact blockMatch_at_empty_prefix (nodes A) 1 (sharpRawAnchoredBalanced A b) a
  have opens (a : K) (ma : a∈M.image ref) :
      ∃ i : Fin 18,i < cut ∧ b i=0 ∧ reflectedClock A i=a := by
    obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp ma
    obtain ⟨i,ic,raw,label⟩ := actual_qzero_each_observed_model_has_early_raw strict ho f6
      allRaw late line head core Qzero (roots x xm) (seen x xm)
    refine ⟨i,ic,raw,?_⟩
    change (1:K)-nodes A i=1-x
    rw [label]
  exact actual_all_raw_zero_head_foreign_at_most_two strict ho f6 allRaw cut0 memW core late Qzero
    F (M.image ref) disj fiveRef opens family

#print axioms actual_qzero_five_model_observations_pay_foreign_cap

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
