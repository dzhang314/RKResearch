module
public import RKResearch.ERK
public import RKCert.ReviewedOrderBridge
public import RKCert.NearOrder.ExactSpineThirteen

@[expose] public section
namespace RKResearch
open scoped Matrix

/-- The explicit list of at most thirteen required rooted trees,
in the public rooted-tree representation. -/
def thirteenSpineTrees (p : ℕ) : List FiniteRootedTree :=
  (RKCert.NearOrder.thirteenSpineTrees p).map RKCert.ReviewedOrderBridge.toReviewed

theorem thirteenSpineTrees_length (p : ℕ) : (thirteenSpineTrees p).length=13 := by
  rw [thirteenSpineTrees,List.length_map,RKCert.NearOrder.thirteenSpineTrees_length]

variable {s p : ℕ} {R : Type*} [CommRing R]
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R}

/-- Only the specified thirteen denominator-cleared order conditions. -/
def HasThirteenSpineOrder (p : ℕ) (A : Matrix (Fin s) (Fin s) R) (b : Fin s→R) : Prop :=
  ∀ t ∈ thirteenSpineTrees p, ((t.factorial : ℕ):R)*(b ⬝ᵥ Φ t A)=1

theorem hasThirteenSpineOrder_iff :
    HasThirteenSpineOrder p A b ↔ RKCert.NearOrder.HasThirteenSpineOrder A b p := by
  constructor
  · intro h t ht
    rw [←RKCert.ReviewedOrderBridge.orderIdentity_toReviewed]
    exact h _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro h t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    rw [RKCert.ReviewedOrderBridge.orderIdentity_toReviewed]
    exact h u hu

theorem HasOrder.hasThirteenSpineOrder (h : HasOrder p A b) (hp : 5≤p) :
    HasThirteenSpineOrder p A b :=
  hasThirteenSpineOrder_iff.mpr
    (RKCert.NearOrder.thirteenSpine_of_treeOrder
      ((RKCert.ReviewedOrderBridge.hasOrder_iff A b p).mp h) hp)

/-- For every order p≥5, thirteen specified tree conditions already
force p+1 stages in an explicit tableau over a nonzero commutative ring. -/
theorem ERK.thirteenSpine_stage_bound [Nontrivial R]
    (ha : ERK A) (h : HasThirteenSpineOrder p A b) (hp : 5≤p) : p+1≤s := by
  apply RKCert.NearOrder.explicit_thirteenSpine_stage_bound
    (A:=A) (b:=b) _ (hasThirteenSpineOrder_iff.mp h) hp
  intro i j hij
  exact ha (Fin.le_def.mpr hij)

end RKResearch
