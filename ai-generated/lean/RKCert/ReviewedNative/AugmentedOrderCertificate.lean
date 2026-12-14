module

public import RKCert.ReviewedNative.SufficientGradedFlags
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Fraction-free graded order certificates

The last coordinate records the power of the stage denominator. The
graft is bilinear, so closure of a graded certificate can be checked
on its generator pairs, without listing the trees or using field rank.
-/
namespace RKResearch.Certified.Graded.AugmentedOrder

open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

abbrev Augmented (ι R : Type*) := (ι → R) × R

/-- If `B = D • A`, the first component is the normalized tree
column of `A` multiplied by `D^(order - 1)`. -/
def column (B : Matrix ι ι R) (D : R) (t : FiniteRootedTree) : Augmented ι R :=
  (normTree B t, D ^ ((t.order : ℕ) - 1))

/-- Attaching a branch of order `m`. The first factor is the column
of the base tree; the second is the column of the branch. -/
def graft (B : Matrix ι ι R) (D : R) (m : ℕ) :
    Augmented ι R →ₗ[R] Augmented ι R →ₗ[R] Augmented ι R :=
  (LinearMap.mul R (Augmented ι R)).compl₂
    (((m : R) • mat B).prodMap (D • LinearMap.id))

@[simp] theorem graft_apply (B : Matrix ι ι R) (D : R) (n : ℕ) (x y : Augmented ι R) :
    graft B D n x y = (x.1 * ((n : R) • mat B y.1), x.2 * (D * y.2)) := rfl

@[simp] theorem column_leaf (B : Matrix ι ι R) (D : R) : column B D .leaf = 1 := by
  simp [column, order]

private theorem order_sub_one_join (t u : FiniteRootedTree) :
    ((t ◂ u).order : ℕ) - 1 = (t.order : ℕ) - 1 + ((u.order : ℕ) - 1) + 1 := by
  have ht := t.order.pos
  have hu := u.order.pos
  simp only [order, PNat.add_coe]
  omega

theorem column_join (B : Matrix ι ι R) (D : R) (t u : FiniteRootedTree) :
    column B D (t ◂ u) = graft B D u.order (column B D t) (column B D u) := by
  apply Prod.ext
  · exact SufficientFlags.normalized_join B t u
  · change D ^ (((t ◂ u).order : ℕ) - 1) =
      D ^ ((t.order : ℕ) - 1) * (D * D ^ ((u.order : ℕ) - 1))
    rw [order_sub_one_join, pow_succ, pow_add]
    ac_rfl

/-- The order-`n` residual on an augmented column. Here `bD`
is the cleared output row, and `D` its denominator. -/
def balance (bD : ι → R) (D : R) (n : ℕ) : Augmented ι R →ₗ[R] R :=
  (n : R) • (row bD).comp (LinearMap.fst _ _ _) - D • LinearMap.snd _ _ _

@[simp] theorem balance_apply (bD : ι → R) (D : R) (n : ℕ) (x : Augmented ι R) :
    balance bD D n x = (n : R) * (bD ⬝ᵥ x.1) - D * x.2 := rfl

private theorem normTree_scale (A : Matrix ι ι R) (D : R) (t : FiniteRootedTree) :
    normTree (D • A) t = D ^ ((t.order : ℕ) - 1) • normTree A t := by
  induction t with
  | leaf => simp [order]
  | butcherProduct t u ih₁ ih₂ =>
    rw [SufficientFlags.normalized_join, SufficientFlags.normalized_join,
      ih₁, ih₂, order_sub_one_join, pow_succ, pow_add]
    ext i
    simp only [mat_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul]
    ac_rfl

private theorem balance_scale (A : Matrix ι ι R) (b : ι → R) (D : R) (t : FiniteRootedTree) :
    balance (D • b) D t.order (column (D • A) D t) =
      D ^ (t.order : ℕ) * (((t.factorial : ℕ) : R) * (b ⬝ᵥ Φ t A) - 1) := by
  have h : D ^ (t.order : ℕ) = D ^ ((t.order : ℕ) - 1) * D := by
    rw [← pow_succ, Nat.sub_add_cancel t.order.pos]
  simp only [balance_apply, column]
  rw [normTree_scale]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, normTree, factorial,
    PNat.mul_coe, Nat.cast_mul, h]
  ring

private theorem map_balance_column (f : R →+* S) (B : Matrix ι ι R)
    (bD : ι → R) (D : R) (t : FiniteRootedTree) :
    f (balance bD D t.order (column B D t)) =
      balance (f ∘ bD) (f D) t.order (column (B.map f) (f D) t) := by
  simp only [balance_apply, column, normTree, dotProduct_smul, smul_eq_mul,
    map_sub, map_mul, map_pow, map_natCast, RingHom.map_dotProduct, map_Φ]

/-- The spans of all order-`n` augmented tree columns. -/
def exactSpan (B : Matrix ι ι R) (D : R) (n : ℕ) : Submodule R (Augmented ι R) :=
  Submodule.span R { x | ∃ t : FiniteRootedTree, (t.order : ℕ) = n ∧ column B D t = x }

theorem column_mem_exactSpan (B : Matrix ι ι R) (D : R) (t : FiniteRootedTree) :
    column B D t ∈ exactSpan B D t.order := Submodule.subset_span ⟨t, rfl, rfl⟩

/-- To check graded graft closure it suffices to check generator pairs. -/
theorem graft_mem_of_generator_pairs {B : Matrix ι ι R} {D : R} {n : ℕ}
    {U V : Set (Augmented ι R)} {W : Submodule R (Augmented ι R)}
    (h : ∀ x ∈ U, ∀ y ∈ V, graft B D n x y ∈ W)
    {x y : Augmented ι R} (hx : x ∈ Submodule.span R U) (hy : y ∈ Submodule.span R V) :
    graft B D n x y ∈ W := by
  have left : Submodule.span R U ≤ W.comap ((graft B D n).flip y) := by
    apply Submodule.span_le.mpr
    intro u hu
    have right : Submodule.span R V ≤ W.comap (graft B D n u) :=
      Submodule.span_le.mpr (fun y hy => h u hu y hy)
    exact right hy
  exact left hx

/-- The exact graded spans themselves obey the graft closure. -/
theorem graft_mem_exactSpan {B : Matrix ι ι R} {D : R} {a n : ℕ} {x y : Augmented ι R}
    (hx : x ∈ exactSpan B D a) (hy : y ∈ exactSpan B D n) :
    graft B D n x y ∈ exactSpan B D (a+n) := by
  apply graft_mem_of_generator_pairs _ hx hy
  rintro _ ⟨t, rfl, rfl⟩ _ ⟨u, rfl, rfl⟩
  rw [← column_join]
  simpa only [order, PNat.add_coe] using column_mem_exactSpan B D (t ◂ u)

theorem exactSpan_one (B : Matrix ι ι R) (D : R) :
    exactSpan B D 1 = Submodule.span R {1} := by
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨t, ht, rfl⟩
    cases t with
    | leaf => rw [column_leaf]; exact Submodule.subset_span (Set.mem_singleton _)
    | butcherProduct t u =>
      have ht₀ := t.order.pos
      have hu₀ := u.order.pos
      simp only [order, PNat.add_coe] at ht
      omega
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, ← column_leaf B D]
    exact column_mem_exactSpan B D .leaf

/-- The exact span at order greater than one is generated by grafts
from earlier positive orders. One may use any generators of those spans. -/
theorem exactSpan_eq_span_grafts (B : Matrix ι ι R) (D : R) {n : ℕ} (hn : 2 ≤ n) :
    exactSpan B D n = Submodule.span R {z |
      ∃ a m : ℕ, 0 < a ∧ 0 < m ∧ a+m=n ∧
        ∃ x ∈ exactSpan B D a, ∃ y ∈ exactSpan B D m, graft B D m x y = z} := by
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨t, ht, rfl⟩
    cases t with
    | leaf => simp [order] at ht; omega
    | butcherProduct t u =>
      exact Submodule.subset_span ⟨t.order, u.order, t.order.pos, u.order.pos,
        by simpa only [order, PNat.add_coe] using ht,
        column B D t, column_mem_exactSpan B D t, column B D u, column_mem_exactSpan B D u,
        (column_join B D t u).symm⟩
  · rintro _ ⟨a, m, _, _, rfl, x, hx, y, hy, rfl⟩
    exact graft_mem_exactSpan hx hy

/-- Every choice of graded submodules with the leaf and graft closure
contains the genuine tree columns up to the stated degree. -/
theorem exactSpan_le_of_closed {B : Matrix ι ι R} {D : R} {p : ℕ}
    (W : ℕ → Submodule R (Augmented ι R))
    (leaf : 1 ∈ W 1)
    (closed : ∀ a n, 0 < a → 0 < n → a+n ≤ p →
      ∀ x ∈ W a, ∀ y ∈ W n, graft B D n x y ∈ W (a+n)) :
    ∀ n ≤ p, exactSpan B D n ≤ W n := by
  intro n hn
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl, rfl⟩
  induction t with
  | leaf => simpa [order] using leaf
  | butcherProduct t u iht ihu =>
    simp only [order, PNat.add_coe] at hn ⊢
    rw [column_join]
    exact closed _ _ t.order.pos u.order.pos hn _ (iht (by omega)) _ (ihu (by omega))

/-- A coefficient map need not be injective. In particular this tests
the order after reduction modulo any integer that leaves the denominator
invertible. The semilinear kernel retains the integral span, not its
saturation in a field. -/
theorem hasOrder_iff_exactSpan_le {B : Matrix ι ι R} {bD : ι → R} {D : R}
    (f : R →+* S) {A : Matrix ι ι S} {b : ι → S} {p : ℕ}
    (hA : B.map f = f D • A) (hb : f ∘ bD = f D • b) (hD : IsUnit (f D)) :
    HasOrder p A b ↔ ∀ n, 0 < n → n ≤ p →
      exactSpan B D n ≤ (f.toSemilinearMap.comp (balance bD D n)).ker := by
  have eval (t : FiniteRootedTree) :
      f (balance bD D t.order (column B D t)) = 0 ↔
        (((t.factorial : ℕ) : S) * (b ⬝ᵥ Φ t A)) = 1 := by
    rw [map_balance_column, hA, hb, balance_scale]
    constructor
    · intro h
      exact sub_eq_zero.mp ((hD.pow _).mul_left_cancel (h.trans (mul_zero _).symm))
    · intro h
      rw [h, sub_self, mul_zero]
  constructor
  · intro h n _ hn
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl, rfl⟩
    exact (eval t).mpr (h t hn)
  · intro h t ht
    exact (eval t).mp (h _ t.order.pos ht (column_mem_exactSpan B D t))

/-- A finite certificate may use any closed graded bands. Supplying
spans of explicit generators reduces closure to `graft_mem_of_generator_pairs`,
and the order checks to linearity of `balance`. -/
theorem hasOrder_of_closed {B : Matrix ι ι R} {bD : ι → R} {D : R}
    (f : R →+* S) {A : Matrix ι ι S} {b : ι → S} {p : ℕ}
    (hA : B.map f = f D • A) (hb : f ∘ bD = f D • b) (hD : IsUnit (f D))
    (W : ℕ → Submodule R (Augmented ι R)) (leaf : 1 ∈ W 1)
    (closed : ∀ a n, 0 < a → 0 < n → a+n ≤ p →
      ∀ x ∈ W a, ∀ y ∈ W n, graft B D n x y ∈ W (a+n))
    (silent : ∀ n, 0 < n → n ≤ p → W n ≤ (f.toSemilinearMap.comp (balance bD D n)).ker) :
    HasOrder p A b :=
  (hasOrder_iff_exactSpan_le f hA hb hD).mpr
    (fun n hn hp => (exactSpan_le_of_closed W leaf closed n hp).trans (silent n hn hp))

end RKResearch.Certified.Graded.AugmentedOrder
