module

public import RKPhysicalClockPairCensus
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Three active head labels already force a literal pair -/
namespace RKResearch.Certified.Graded

open scoped BigOperators

theorem some_exact_pair_of_three_head_clocks {X : Type*} [DecidableEq X]
    (L H : Finset X) (inL : H⊆L) (n : X→ℕ)
    (seven : L.card=7) (twelve : (∑ a∈L,n a)=12) (three : 3≤H.card)
    (present : ∀ a∈L,1≤n a) (paired : ∀ a∈H,2≤n a) :
    ∃ a∈H,n a=2 := by
  by_contra! none
  have more (a : X) (ha : a∈L) : 1+(if a∈H then 2 else 0)≤n a := by
    by_cases hit : a∈H
    · rw [ite_eq_left hit]
      have low := paired a hit
      have notTwo := none a hit
      omega
    · simpa only [ite_eq_right hit,add_zero] using present a ha
  have filter : L.filter (fun a=>a∈H)=H := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨inL h,h⟩⟩
  have bonus : (∑ a∈L,if a∈H then (2:ℕ) else 0)=2*H.card := by
    rw [←Finset.sum_filter,filter]
    simp [Nat.mul_comm]
  have baseline : (∑ _a∈L,(1:ℕ))=L.card := by simp
  have bound : L.card+2*H.card≤12 := by
    rw [←twelve,←bonus,←baseline,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum more
  omega

#print axioms some_exact_pair_of_three_head_clocks

end RKResearch.Certified.Graded
end
