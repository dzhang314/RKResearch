module

public import RKResearch.OrderConditions

@[expose] public section

/-! A finite multiplicative stage model gives the ordinary reviewed RK order
once its update and output agree with the actual physical coordinates. -/

namespace RKResearch.StageAlgebraOrder

open FiniteRootedTree
open scoped Matrix

variable {J S R ι : Type*} [Monoid S] [CommSemiring R] [Fintype ι]

/-- Evaluate a rooted tree in a compressed stage algebra; no linearity of the
update is required for the structural transfer. -/
def modelWeight (step : S → S) : FiniteRootedTree → S
  | .leaf => 1
  | .butcherProduct a c => modelWeight step a * step (modelWeight step c)

/-- Evaluating a compressed weight at all the physical stages gives the
reviewed Butcher weight vector, if the concrete stage update intertwines. -/
theorem map_weight (step : S → S) (read : S →* (ι → R)) (A : Matrix ι ι R)
    (hstep : ∀ x, read (step x) = A *ᵥ read x) (t : FiniteRootedTree) :
    read (modelWeight step t) = Φ t A := by
  induction t with
  | leaf => exact read.map_one
  | butcherProduct a c ha hc =>
      simp only [modelWeight, map_mul, hstep, ha, hc, Φ]

/-- A bounded family of labels, its integral forest densities, its stage
vectors, and a transition for appending a child. Only transitions within
the requested order are hypotheses. -/
structure Bank (J S : Type*) [Monoid S] (step : S → S) (p : ℕ) where
  nodeCount : J → ℕ
  forestDensity : J → ℕ
  value : J → S
  leaf : J
  app : J → J → J
  leaf_count : nodeCount leaf = 1
  leaf_forest : forestDensity leaf = 1
  leaf_value : value leaf = 1
  app_count : ∀ a c, nodeCount a + nodeCount c ≤ p →
    nodeCount (app a c) = nodeCount a + nodeCount c
  app_forest : ∀ a c, nodeCount a + nodeCount c ≤ p →
    forestDensity (app a c) = forestDensity a * (nodeCount c * forestDensity c)
  app_value : ∀ a c, nodeCount a + nodeCount c ≤ p →
    value (app a c) = value a * step (value c)

/-- Induct over all reviewed ordered presentations, not just the emitted
list. There is no assumption that the label type has no duplicates. -/
theorem Bank.cover {step : S → S} {p : ℕ} (b : Bank J S step p) (t : FiniteRootedTree)
    (hp : (t.order : ℕ) ≤ p) :
    ∃ j, b.nodeCount j = (t.order : ℕ) ∧ b.forestDensity j = (t.forestFactorial : ℕ) ∧
      b.value j = modelWeight step t := by
  induction t with
  | leaf =>
      exact ⟨b.leaf, b.leaf_count, b.leaf_forest, b.leaf_value⟩
  | butcherProduct a c ha hc =>
      have bound : (a.order : ℕ) + (c.order : ℕ) ≤ p := by
        simpa only [FiniteRootedTree.order, PNat.add_coe] using hp
      obtain ⟨i,hi,fi,vi⟩ := ha (Nat.le_trans (Nat.le_add_right _ _) bound)
      obtain ⟨j,hj,fj,vj⟩ := hc (Nat.le_trans (Nat.le_add_left _ _) bound)
      have hsum : b.nodeCount i + b.nodeCount j ≤ p := by simpa only [hi,hj] using bound
      refine ⟨b.app i j, ?_, ?_, ?_⟩
      · simp only [b.app_count i j hsum, hi,hj, FiniteRootedTree.order, PNat.add_coe]
      · simp only [b.app_forest i j hsum, fi,hj,fj, forestFactorial, PNat.mul_coe]
      · simp only [b.app_value i j hsum, vi,vj, modelWeight]

/-- The advertised native target: any bank meeting the finite tree tests
gives the *reviewed* ordinary order; it is not a different order notion. -/
theorem Bank.hasOrder {step : S → S} {p : ℕ} (b : Bank J S step p)
    (read : S →* (ι → R)) (A : Matrix ι ι R) (w : ι → R) (out : S → R)
    (hstep : ∀ x, read (step x) = A *ᵥ read x)
    (hout : ∀ x, w ⬝ᵥ read x = out x)
    (hvals : ∀ i, ((b.nodeCount i * b.forestDensity i : ℕ) : R) * out (b.value i) = 1) :
    HasOrder p A w := by
  intro t ht
  obtain ⟨i,hi,fi,vi⟩ := b.cover t ht
  rw [← map_weight step read A hstep t, hout]
  simpa only [hi, fi, vi, factorial, PNat.mul_coe] using hvals i

end RKResearch.StageAlgebraOrder
