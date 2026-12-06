module

public import RKResearch.ERK
public import RKCert.ReviewedOrderBridge
public import RKCert.NearOrder.ExactSpineObstruction

@[expose] public section

/-! Sparse exact-order obstruction in the public RKResearch rooted-tree API.
The proof is supplied by the independently checked ring-general window lemma. -/

namespace RKResearch
open scoped Matrix

namespace FiniteRootedTree

/-- Extend a rooted tree by r unary roots. -/
def spineExtension : ℕ → FiniteRootedTree → FiniteRootedTree
  | 0,t => t
  | r+1,t => .butcherProduct .leaf (spineExtension r t)

/-- The tree of the Butcher weight vector A^r C^j A^k 1. -/
def spineTree (r j k : ℕ) : FiniteRootedTree :=
  spineExtension r ((spineExtension k .leaf).addBush j)

end FiniteRootedTree

namespace SpineOrderBridge

open RKCert.ReviewedOrderBridge

theorem extend_toReviewed (r : ℕ) (t : RKCert.Tree) :
    toReviewed (RKCert.NearOrder.extendSpine r t) =
      FiniteRootedTree.spineExtension r (toReviewed t) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [RKCert.NearOrder.extendSpine,toReviewed,
      FiniteRootedTree.spineExtension,ih]

theorem chain_toReviewed (k : ℕ) :
    toReviewed (RKCert.Tree.chain k) =
      FiniteRootedTree.spineExtension k .leaf := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [RKCert.Tree.chain,toReviewed,FiniteRootedTree.spineExtension,ih]

theorem leaves_toReviewed (j : ℕ) (t : RKCert.Tree) :
    toReviewed (RKCert.Tree.addLeaves j t) = (toReviewed t).addBush j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [RKCert.Tree.addLeaves,toReviewed,FiniteRootedTree.addBush,ih]

theorem spine_toReviewed (r j k : ℕ) :
    toReviewed (RKCert.NearOrder.spineTree r j k) =
      FiniteRootedTree.spineTree r j k := by
  rw [RKCert.NearOrder.spineTree,FiniteRootedTree.spineTree,
    extend_toReviewed,leaves_toReviewed,chain_toReviewed]

end SpineOrderBridge

variable {s p : ℕ} {R : Type*} [CommSemiring R]
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

/-- Only the spine trees with at most three added leaves, and grade among
p-3,p-2,p-1,p. No division in the coefficient ring is used. -/
def HasTopSpineOrder (p : ℕ) (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) : Prop :=
  ∀ r j k : ℕ, j ≤ 3 → p-3 ≤ k+j+r+1 → k+j+r+1 ≤ p →
    (((FiniteRootedTree.spineTree r j k).factorial : ℕ):R) *
      (b ⬝ᵥ Φ (FiniteRootedTree.spineTree r j k) A)=1

theorem hasTopSpineOrder_iff :
    HasTopSpineOrder p A b ↔ RKCert.NearOrder.HasTopSpineOrder A b p := by
  constructor
  · intro h r j k hj hl hr
    have ht := h r j k hj hl hr
    rw [← SpineOrderBridge.spine_toReviewed,
      RKCert.ReviewedOrderBridge.orderIdentity_toReviewed] at ht
    exact ht
  · intro h r j k hj hl hr
    rw [← SpineOrderBridge.spine_toReviewed,
      RKCert.ReviewedOrderBridge.orderIdentity_toReviewed]
    exact h r j k hj hl hr

theorem HasOrder.hasTopSpineOrder (h : HasOrder p A b) :
    HasTopSpineOrder p A b :=
  hasTopSpineOrder_iff.mpr
    (RKCert.NearOrder.topSpine_of_treeOrder
      ((RKCert.ReviewedOrderBridge.hasOrder_iff A b p).mp h))

section Ring

variable {K : Type*} [CommRing K] [Nontrivial K]
variable {D : Matrix (Fin s) (Fin s) K} {w : Fin s → K}

/-- The O(p)-sized top-spine order conditions already exclude p or fewer
explicit stages, over every nonzero commutative unital ring. -/
theorem ERK.topSpine_stage_bound (hA : ERK D) (h : HasTopSpineOrder p D w)
    (hp : 5 ≤ p) : p+1 ≤ s := by
  apply RKCert.NearOrder.explicit_topSpine_stage_bound
    (A:=D) (b:=w) (p:=p) _ (hasTopSpineOrder_iff.mp h) hp
  intro i j hij
  exact hA (Fin.le_def.mpr hij)

/-- Full order is an immediate corollary of the sparse theorem. -/
theorem ERK.order_stage_bound_via_spines (hA : ERK D) (h : HasOrder p D w)
    (hp : 5 ≤ p) : p+1 ≤ s :=
  hA.topSpine_stage_bound h.hasTopSpineOrder hp

end Ring
end RKResearch
