module

public import RKCert.NearOrder.FullChainIdentifiability
public import RKCert.NearOrder.ExactSpineReviewed

@[expose] public section

/-! Full-chain identifiability in the public RKResearch rooted-tree API. -/
namespace RKResearch
open scoped Matrix
open RKCert.ReviewedOrderBridge

namespace FiniteRootedTree

/-- Rooted sum of chains with i and j edges, followed by s−1−i extensions. -/
def fullChainCoordinateTree (s i j : ℕ) : FiniteRootedTree :=
  toReviewed (RKCert.NearOrder.coordinateTree s i j)

theorem order_fullChainCoordinateTree {s i j : ℕ} (hi : i<s) :
    ((fullChainCoordinateTree s i j).order : ℕ)=s+j := by
  rw [fullChainCoordinateTree, order_toReviewed, RKCert.NearOrder.order_coordinateTree hi]

end FiniteRootedTree

variable {R : Type*} [CommRing R] {s : ℕ}
variable {A A' : Matrix (Fin s) (Fin s) R} {b b' : Fin s → R}

/-- The s chains and s(s−1)/2 one-fork coordinate trees determine an
explicit tableau whenever the full chain elementary weight is a unit. -/
theorem ERK.eq_of_fullChainCoordinates (ha : ERK A) (ha' : ERK A') (hs : 1≤s)
    (hu : IsUnit (b ⬝ᵥ Φ (FiniteRootedTree.spineExtension (s-1) .leaf) A))
    (hc : ∀ j<s, b ⬝ᵥ Φ (FiniteRootedTree.spineExtension j .leaf) A =
       b' ⬝ᵥ Φ (FiniteRootedTree.spineExtension j .leaf) A')
    (hf : ∀ (i : Fin s) (j : ℕ), 0 < j → j ≤ i.val →
       b ⬝ᵥ Φ (FiniteRootedTree.fullChainCoordinateTree s i.val j) A =
       b' ⬝ᵥ Φ (FiniteRootedTree.fullChainCoordinateTree s i.val j) A') :
    A=A' ∧ b=b' := by
  apply RKCert.NearOrder.explicit_eq_of_chain_coordinates
    (A:=A) (A':=A') (b:=b) (b':=b')
    (fun i j hij => ha (Fin.le_def.mpr hij))
    (fun i j hij => ha' (Fin.le_def.mpr hij)) hs
  · rw [← weight_toReviewed, SpineOrderBridge.chain_toReviewed]
    exact hu
  · intro j hj
    rw [← weight_toReviewed, ← weight_toReviewed, SpineOrderBridge.chain_toReviewed]
    exact hc j hj
  · intro i j hpos hij
    simpa only [FiniteRootedTree.fullChainCoordinateTree, weight_toReviewed] using hf i j hpos hij

/-- In the full-chain stratum, equality of all raw elementary weights
through order 2s−1 implies equality of the actual explicit tableaux. -/
theorem ERK.eq_of_elementaryWeights_through_twice_stages
    (ha : ERK A) (ha' : ERK A') (hs : 1≤s)
    (hu : IsUnit (b ⬝ᵥ Φ (FiniteRootedTree.spineExtension (s-1) .leaf) A))
    (hw : ∀ t : FiniteRootedTree, (t.order : ℕ)≤2*s-1 → b ⬝ᵥ Φ t A=b' ⬝ᵥ Φ t A') :
    A=A' ∧ b=b' := by
  apply RKCert.NearOrder.explicit_eq_of_weights_through_twice_stages
    (A:=A) (A':=A') (b:=b) (b':=b')
    (fun i j hij => ha (Fin.le_def.mpr hij))
    (fun i j hij => ha' (Fin.le_def.mpr hij)) hs
  · rw [← weight_toReviewed, SpineOrderBridge.chain_toReviewed]
    exact hu
  · intro t ht
    simpa only [weight_toReviewed] using hw (toReviewed t) (by simpa only [order_toReviewed] using ht)

end RKResearch
