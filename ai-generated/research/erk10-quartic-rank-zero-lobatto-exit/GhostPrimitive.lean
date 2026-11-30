module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.ERK10.GhostPrimitive

open scoped BigOperators

variable {K α : Type*} [CommRing K]

/-- A literal full adjoint moment replaces every actual ghost tap, even
when many actual donors share one numerical clock. -/
theorem substitute (G L : Finset α) (h q p a : α → K) (j : K)
    (hMoment : (∑ i ∈ G, h i*q i*p i) + (∑ i ∈ L, h i*q i*p i) = 0)
    (hPrim : (∑ i ∈ L, a i*p i) + (∑ i ∈ G, h i*q i*p i) = j) :
    (∑ i ∈ L, (a i-h i*q i)*p i) = j := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  linear_combination hPrim-hMoment

#print axioms substitute

end RKResearch.ERK10.GhostPrimitive
