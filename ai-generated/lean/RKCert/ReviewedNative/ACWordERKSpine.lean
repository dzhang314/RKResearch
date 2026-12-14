module

public import RKCert.ReviewedNative.ACWordOrder
public import RKCert.NearOrder.ExactSpineReviewed

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch

private theorem acWordTree_spineExtension (r : ℕ) {t : FiniteRootedTree}
    (ht : ACWordTree t) : ACWordTree (FiniteRootedTree.spineExtension r t) := by
  induction r with
  | zero => exact ht
  | succ r ih => exact ACWordTree.primitive ih

private theorem acWordTree_addBush (j : ℕ) {t : FiniteRootedTree}
    (ht : ACWordTree t) : ACWordTree (t.addBush j) := by
  induction j with
  | zero => exact ht
  | succ j ih => exact ACWordTree.clock ih

/-- The literal reviewed spine is an A,C word tree. -/
theorem ACWordTree.spineTree (r j k : ℕ) :
    ACWordTree (FiniteRootedTree.spineTree r j k) := by
  unfold FiniteRootedTree.spineTree
  exact acWordTree_spineExtension r
    (acWordTree_addBush j (acWordTree_spineExtension k ACWordTree.leaf))

/-- A,C word order supplies the existing sparse top-spine hypotheses. -/
theorem HasACWordOrder.hasTopSpineOrder {s p : ℕ} {R : Type*} [CommSemiring R]
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasACWordOrder p A b) : HasTopSpineOrder p A b := by
  intro r j k _hj _hl hup
  have ht : ((FiniteRootedTree.spineTree r j k).order : ℕ) ≤ p := by
    rw [← SpineOrderBridge.spine_toReviewed r j k,
      RKCert.ReviewedOrderBridge.order_toReviewed, RKCert.NearOrder.order_spineTree]
    exact hup
  exact h _ (ACWordTree.spineTree r j k) ht

end RKResearch.Certified.Graded

namespace RKResearch

open RKResearch.Certified.Graded

/-- Explicit stage obstruction from A,C word order, via the sparse spine bound. -/
theorem ERK.acWord_stage_bound_via_spines {s p : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (hA : ERK A) (h : HasACWordOrder p A b) (hp : 5 ≤ p) : p + 1 ≤ s :=
  hA.topSpine_stage_bound (HasACWordOrder.hasTopSpineOrder h) hp

end RKResearch
