module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Count genuine living pairs without making their weights positive -/
namespace RKResearch.Certified.Graded

open scoped BigOperators

section Counting

variable {X : Type*} [DecidableEq X]

private theorem clock_pair_baseline
    (L W : Finset X) (subset : W⊆L) (k : ℕ) :
    (∑ a∈L,(1+(if a∈W then k else 0)))=L.card+k*W.card := by
  have filterEq : L.filter (fun a=>a∈W)=W := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun m=>⟨subset m,m⟩⟩
  have bonus : (∑ a∈L,if a∈W then k else 0)=k*W.card := by
    rw [←Finset.sum_filter,filterEq]
    simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib,bonus]
  simp

/-- Seven scored labels and twelve physical living rows leave five
extra rows. Each head-active label needs at least two physical rows.
If at most four active labels would forbid an exact pair, all five
extra rows are spent on distinct pairs, with all others singletons. -/
theorem exact_five_physical_head_pairs
    (L W : Finset X) (subset : W⊆L) (n : X→ℕ) (labels : L.card=7)
    (living : (∑ a∈L,n a)=12) (four : 4≤W.card)
    (present : ∀ a∈L,1≤n a) (paired : ∀ a∈W,2≤n a)
    (short : W.card≤4 → ∀ a∈W,n a≠2) :
    W.card=5 ∧ ∀ a∈L,n a=(if a∈W then 2 else 1) := by
  have bound (k : ℕ) (paid : ∀ a∈W,1+k≤n a) : L.card+k*W.card≤12 := by
    rw [←living,←clock_pair_baseline L W subset k]
    apply Finset.sum_le_sum
    intro a aL
    by_cases aW : a∈W
    · simpa only [ite_eq_left aW] using paid a aW
    · rw [ite_eq_right aW,add_zero]
      exact present a aL
  have top := bound 1 paired
  have five : W.card=5 := by
    by_contra! other
    have atMostFour : W.card≤4 := by omega
    have impossible := bound 2 (fun a aW=>by
      have lo := paired a aW
      have no := short atMostFour a aW
      omega)
    omega
  have localBase (a : X) :
      (1+(if a∈W then 1 else 0))=(if a∈W then 2 else 1) := by
    by_cases m : a∈W <;> simp [m]
  have best (a : X) (aL : a∈L) : 1+(if a∈W then 1 else 0)≤n a := by
    by_cases aW : a∈W
    · simpa only [ite_eq_left aW] using paired a aW
    · rw [ite_eq_right aW,add_zero]
      exact present a aL
  refine ⟨five,fun a aL=>?_⟩
  rw [←localBase a]
  by_contra no
  have less : 1+(if a∈W then 1 else 0)<n a :=
    lt_of_le_of_ne (best a aL) (Ne.symm no)
  have strict := Finset.sum_lt_sum (fun x xL=>best x xL) ⟨a,aL,less⟩
  rw [clock_pair_baseline L W subset 1,labels,five,living] at strict
  omega

end Counting

section SignedPair

variable {K : Type*} [Field K]

/-- A balanced pair of actual nonzero head values with nonzero aggregate
ordinary mass has a nonzero second moment. Negative individual weights
are allowed throughout. -/
theorem signed_head_pair_second_nonzero (b d x y : K)
    (balance : b*x+d*y=0) (mass : b+d≠0) (hx : x≠0) (hy : y≠0) :
    x≠y ∧ b*x^2+d*y^2≠0 := by
  constructor
  · intro equal
    subst y
    rw [←add_mul] at balance
    exact (mul_ne_zero mass hx) balance
  · have second : b*x^2+d*y^2=(-x*y)*(b+d) := by
      linear_combination (x+y)*balance
    rw [second]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hy) mass

end SignedPair

#print axioms exact_five_physical_head_pairs
#print axioms signed_head_pair_second_nonzero

end RKResearch.Certified.Graded
end
