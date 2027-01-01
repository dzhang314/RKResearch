module
public import RKCert.ReviewedNative.RootedTreeAugmentedSpan
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.FixedStageFeasibility
open RKResearch
open RKResearch.Certified.RootedTreeAugmentedSpan
open scoped Matrix BigOperators

section Ring
variable {ι K : Type*} [Fintype ι] [CommRing K]

/-- The augmented row is the previous forest feature with its root
factorial restored, so its last coordinate is the exact target one. -/
def orderRow (A : Matrix ι ι K) (t : FiniteRootedTree) : Feature ι K :=
  ((degree t : K) • forestVector A t, 1)

def rowSet (A : Matrix ι ι K) (p : ℕ) : Set (Feature ι K) :=
  orderRow A '' {t : FiniteRootedTree | degree t ≤ p}

def rowSpan (A : Matrix ι ι K) (p : ℕ) : Submodule K (Feature ι K) :=
  Submodule.span K (rowSet A p)

theorem residual_orderRow (A : Matrix ι ι K) (b : ι → K) (t : FiniteRootedTree) :
    residual b 1 1 (orderRow A t) =
      (t.factorial : K)*(b ⬝ᵥ Φ t A)-1 := by
  simp only [residual, orderRow, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, one_mul, dotProduct_smul, smul_eq_mul]
  rw [order_mul_out_forestVector]

theorem hasOrder_iff_annihilates (A : Matrix ι ι K) (b : ι → K) (p : ℕ) :
    HasOrder p A b ↔ rowSpan A p ≤ (residual b 1 1).ker := by
  rw [rowSpan, Submodule.span_le]
  constructor
  · intro h x hx
    obtain ⟨t, ht, rfl⟩ := hx
    apply LinearMap.mem_ker.mpr
    rw [residual_orderRow, h t ht, sub_self]
  · intro h t ht
    have hz := LinearMap.mem_ker.mp (h (Set.mem_image_of_mem _ ht))
    rw [residual_orderRow, sub_eq_zero] at hz
    exact hz

/-- A linear combination of the order rows equal to (0,1) is an
obstruction over every nontrivial commutative ring. -/
theorem inconsistent_of_mem (A : Matrix ι ι K) (p : ℕ) [Nontrivial K]
    (h : (0,1) ∈ rowSpan A p) : ¬ ∃ b, HasOrder p A b := by
  rintro ⟨b,hb⟩
  have hz := LinearMap.mem_ker.mp ((hasOrder_iff_annihilates A b p).mp hb h)
  simp [residual] at hz

end Ring

section Field
variable {ι K : Type*} [Fintype ι] [Field K]

/-- A linear functional on stage vectors is represented by its values
on the coordinate unit vectors. -/
theorem dot_representation [DecidableEq ι] (f : Feature ι K →ₗ[K] K) (x : ι → K) :
    f (x,0) = ∑ i, x i*f (Pi.single i 1,0) := by
  let g := f.comp (LinearMap.inl K (ι → K) K)
  change g x = ∑ i, x i*g (Pi.single i 1)
  have h : x = ∑ i, x i • (Pi.single i 1 : ι → K) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [h]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Exact alternative at a fixed stage matrix: either an order-p
output exists, or the order rows span the last coordinate vector.
No order on the field or factorial invertibility is required. -/
theorem feasible_iff_not_mem (A : Matrix ι ι K) (p : ℕ) :
    (∃ b, HasOrder p A b) ↔ (0,1) ∉ rowSpan A p := by
  constructor
  · intro h hm
    exact inconsistent_of_mem A p hm h
  · intro h
    classical
    obtain ⟨f,hf,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    let b : ι → K := fun i => -f (Pi.single i 1,0)/f (0,1)
    refine ⟨b, ?_⟩
    rw [hasOrder_iff_annihilates]
    intro x hx
    have hz : f x=0 := by
      have hmx : f x ∈ (rowSpan A p).map f := ⟨x,hx,rfl⟩
      rw [hm, Submodule.mem_bot] at hmx
      exact hmx
    rcases x with ⟨v,r⟩
    have hsplit : ((v,r) : Feature ι K) = (v,0)+r • (0,1) := by simp
    rw [hsplit,map_add,map_smul,smul_eq_mul,dot_representation] at hz
    apply LinearMap.mem_ker.mpr
    simp only [residual, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, one_mul, dotProduct, b]
    have hdot : (∑ i, -f (Pi.single i 1,0)/f (0,1)*v i) =
        -(∑ i, v i*f (Pi.single i 1,0))/f (0,1) := by
      rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdot, sub_eq_zero, div_eq_iff hf]
    exact neg_eq_iff_add_eq_zero.mpr hz

/-- A basis consisting of actual order rows uses no more rows than
the number of stages plus one. -/
theorem exists_tree_basis (A : Matrix ι ι K) (p : ℕ) :
    ∃ (m : ℕ) (ts : Fin m → FiniteRootedTree),
      m ≤ Fintype.card ι+1 ∧ m = Module.finrank K (rowSpan A p) ∧
      (∀ i, degree (ts i) ≤ p) ∧
      Submodule.span K (Set.range (fun i => orderRow A (ts i))) = rowSpan A p ∧
      LinearIndependent K (fun i => orderRow A (ts i)) := by
  classical
  obtain ⟨f,hf,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (rowSet A p)
  have hpre : ∀ i, ∃ t, degree t ≤ p ∧ orderRow A t = f i := fun i => hf i
  choose ts ht he using hpre
  refine ⟨Module.finrank K (Submodule.span K (rowSet A p)), ts, ?_, rfl, ht, ?_, ?_⟩
  · have hb := Submodule.finrank_le (Submodule.span K (rowSet A p))
    simpa only [Feature, Module.finrank_prod, Module.finrank_pi, Module.finrank_self] using hb
  · have hfun : (fun i => orderRow A (ts i)) = f := funext he
    rw [hfun]
    exact hs
  · have hfun : (fun i => orderRow A (ts i)) = f := funext he
    rw [hfun]
    exact hi

/-- The selected tree basis suffices to verify every output at this A,
not merely one output that was used during the selection. -/
theorem hasOrder_iff_basis (A : Matrix ι ι K) (p m : ℕ)
    (ts : Fin m → FiniteRootedTree)
    (hs : Submodule.span K (Set.range (fun i => orderRow A (ts i))) = rowSpan A p)
    (b : ι → K) :
    HasOrder p A b ↔ ∀ i, ((ts i).factorial : K)*(b ⬝ᵥ Φ (ts i) A)=1 := by
  rw [hasOrder_iff_annihilates, ← hs, Submodule.span_le]
  constructor
  · intro h i
    have hz := LinearMap.mem_ker.mp (h (Set.mem_range_self i))
    rwa [residual_orderRow, sub_eq_zero] at hz
  · rintro h _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [residual_orderRow, h i, sub_self]

/-- If no output can satisfy the order conditions at a fixed A, there
is a linear inconsistency certificate made of at most s+1 actual
rooted-tree conditions. The converse holds as well. -/
theorem infeasible_iff_short_witness (A : Matrix ι ι K) (p : ℕ) :
    (¬ ∃ b, HasOrder p A b) ↔
      ∃ (m : ℕ) (ts : Fin m → FiniteRootedTree) (c : Fin m → K),
        m ≤ Fintype.card ι+1 ∧ (∀ i, degree (ts i) ≤ p) ∧
        (∑ i, c i • orderRow A (ts i)) = (0,1) := by
  classical
  constructor
  · intro h
    have hm : (0,1) ∈ rowSpan A p := by
      by_contra hn
      exact h ((feasible_iff_not_mem A p).mpr hn)
    obtain ⟨m,ts,hm',_,ht,hs,_⟩ := exists_tree_basis A p
    rw [← hs] at hm
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    exact ⟨m,ts,c,hm',ht,hc⟩
  · rintro ⟨m,ts,c,_,ht,hc⟩
    apply inconsistent_of_mem A p
    rw [← hc]
    apply Submodule.sum_mem
    intro i _
    exact (rowSpan A p).smul_mem _ (Submodule.subset_span (Set.mem_image_of_mem _ (ht i)))

/-- When an output exists, the stage projection of the augmented row
space is injective. In particular at most s independent rows, rather
than s+1, suffice in the feasible case. -/
theorem feasible_rank_le_stages (A : Matrix ι ι K) (p : ℕ) (b : ι → K)
    (h : HasOrder p A b) :
    Module.finrank K (rowSpan A p) ≤ Fintype.card ι := by
  let g := (LinearMap.fst K (ι → K) K).comp (rowSpan A p).subtype
  have hg : Function.Injective g := by
    intro x y he
    have hx := LinearMap.mem_ker.mp ((hasOrder_iff_annihilates A b p).mp h x.property)
    have hy := LinearMap.mem_ker.mp ((hasOrder_iff_annihilates A b p).mp h y.property)
    have hf : x.val.1 = y.val.1 := he
    simp only [residual, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, one_mul,
      sub_eq_zero] at hx hy
    apply Subtype.ext
    exact Prod.ext hf (hx.symm.trans (by rw [hf]; exact hy))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hg

/-- In the feasible case a list of at most s actual rooted trees
determines all the outputs at this fixed stage matrix. -/
theorem exists_feasible_tree_basis (A : Matrix ι ι K) (p : ℕ)
    (h : ∃ b, HasOrder p A b) :
    ∃ (m : ℕ) (ts : Fin m → FiniteRootedTree),
      m ≤ Fintype.card ι ∧ (∀ i, degree (ts i) ≤ p) ∧
      ∀ b, HasOrder p A b ↔ ∀ i, ((ts i).factorial : K)*(b ⬝ᵥ Φ (ts i) A)=1 := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨m,ts,_,hr,ht,hs,_⟩ := exists_tree_basis A p
  refine ⟨m,ts, ?_,ht, fun w => hasOrder_iff_basis A p m ts hs w⟩
  rw [hr]
  exact feasible_rank_le_stages A p b hb

end Field
end RKResearch.Certified.FixedStageFeasibility
