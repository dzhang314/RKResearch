module

public import RKCert.ReviewedNative.AugmentedOrderCertificate

@[expose] public section

/-! # Integer packets for augmented tree order

Saturate only over the integers. A pivot multiplier need not remain
invertible after changing coefficients: the zero integer residual
is proved before mapping to the target ring.
-/
namespace RKResearch.Certified.Graded.AugmentedOrder

open RKResearch
open scoped Matrix BigOperators

variable {s : ℕ}
abbrev ICol (s : ℕ) := Augmented (Fin s) ℤ

def entry (i : Fin (s+1)) : ICol s →ₗ[ℤ] ℤ :=
  Fin.lastCases (LinearMap.snd _ _ _) (fun j => (LinearMap.proj j).comp (LinearMap.fst _ _ _)) i

@[simp] theorem entry_stage (i : Fin s) (x : ICol s) : entry i.castSucc x = x.1 i := by
  simp [entry]

@[simp] theorem entry_last (x : ICol s) : entry (Fin.last s) x = x.2 := by
  simp [entry]

theorem entries_injective : Function.Injective (fun x : ICol s => fun i => entry i x) := by
  intro x y eq
  exact Prod.ext (funext fun i => by simpa using congrFun eq i.castSucc)
    (by simpa using congrFun eq (Fin.last s))

/-- The linear branch transform is checked once per generator, rather
than recomputing the matrix product for every pair of generators. -/
def branch (B : Matrix (Fin s) (Fin s) ℤ) (D : ℤ) (n : ℕ) (x : ICol s) : ICol s :=
  ((n : ℤ) • mat B x.1, D * x.2)

theorem graft_eq_mul_branch (B : Matrix (Fin s) (Fin s) ℤ) (D : ℤ) (n : ℕ) (x y : ICol s) :
    graft B D n x y = x * branch B D n y := rfl

def saturation (U : Submodule ℤ (ICol s)) : Submodule ℤ (ICol s) where
  carrier := {x | ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ U}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, an, hx⟩ ⟨b, bn, hy⟩
    have hx' : (a*b) • x ∈ U := by rw [mul_comm, ← smul_smul]; exact U.smul_mem b hx
    have hy' : (a*b) • y ∈ U := by rw [← smul_smul]; exact U.smul_mem a hy
    exact ⟨a*b, mul_ne_zero an bn, by rw [smul_add]; exact U.add_mem hx' hy'⟩
  smul_mem' := by
    rintro c x ⟨a, an, hx⟩
    exact ⟨a, an, by rw [smul_comm]; exact U.smul_mem c hx⟩

structure IntegerPacket (s : ℕ) where
  rank : ℕ
  scale : ℤ
  pivot : Fin rank → Fin (s+1)
  rows : Fin rank → ICol s

namespace IntegerPacket

def span (T : IntegerPacket s) : Submodule ℤ (ICol s) :=
  Submodule.span ℤ (Set.range T.rows)

abbrev rep (T : IntegerPacket s) (v : ICol s) : Prop :=
  ∀ j : Fin (s+1), T.scale * entry j v =
    ∑ i : Fin T.rank, entry (T.pivot i) v * entry j (T.rows i)

theorem sat_of_rep (T : IntegerPacket s) (hn : T.scale ≠ 0) {v : ICol s} (h : T.rep v) :
    v ∈ saturation T.span := by
  refine ⟨T.scale, hn, ?_⟩
  have eq : T.scale • v = ∑ i : Fin T.rank, entry (T.pivot i) v • T.rows i := by
    apply entries_injective
    funext j
    simpa only [map_smul, map_sum, smul_eq_mul] using h j
  rw [eq]
  exact T.span.sum_mem (fun i _ => T.span.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))

private theorem sat_graft {B : Matrix (Fin s) (Fin s) ℤ} {D : ℤ} {n : ℕ}
    {U V W : IntegerPacket s}
    (h : ∀ i j, graft B D n (U.rows i) (V.rows j) ∈ saturation W.span)
    {x y : ICol s} (hx : x ∈ saturation U.span) (hy : y ∈ saturation V.span) :
    graft B D n x y ∈ saturation W.span := by
  obtain ⟨a, an, ha⟩ := hx
  obtain ⟨b, bn, hb⟩ := hy
  have lift : graft B D n (a • x) (b • y) ∈ saturation W.span := by
    apply graft_mem_of_generator_pairs (U := Set.range U.rows) (V := Set.range V.rows) _ ha hb
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h i j
  obtain ⟨c, cn, hc⟩ := lift
  refine ⟨c*(a*b), mul_ne_zero cn (mul_ne_zero an bn), ?_⟩
  simpa only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a] using hc

/-- An integer packet can be generated using rational elimination.
Each multiplication is rechecked, and all pivot cancellation occurs
before applying the coefficient map. -/
theorem hasOrder {R : Type*} [CommRing R] {p : ℕ}
    {B : Matrix (Fin s) (Fin s) ℤ} {D : ℤ} {bD : Fin s → ℤ}
    (f : ℤ →+* R) {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (hA : B.map f = f D • A) (hb : f ∘ bD = f D • b) (hD : IsUnit (f D))
    (T : ℕ → IntegerPacket s) (Y : (n : ℕ) → Fin (T n).rank → ICol s)
    (leaf : 1 ∈ (T 1).span)
    (denom : ∀ n, 0 < n → n ≤ p → (T n).scale ≠ 0)
    (branches : ∀ n, 0 < n → n ≤ p → ∀ j i,
      entry i (branch B D n ((T n).rows j)) = entry i (Y n j))
    (closed : ∀ a n, 0 < a → 0 < n → a+n ≤ p → ∀ i j,
      (T (a+n)).rep ((T a).rows i * Y n j))
    (silent : ∀ n, 0 < n → n ≤ p → ∀ i, balance bD D n ((T n).rows i) = 0) :
    HasOrder p A b := by
  refine hasOrder_of_closed f hA hb hD (fun n => saturation (T n).span)
    ⟨1, one_ne_zero, by simpa only [one_smul] using leaf⟩ ?_ ?_
  · intro a n ha hn hp x hx y hy
    apply sat_graft _ hx hy
    intro i j
    have eq : branch B D n ((T n).rows j) = Y n j :=
      entries_injective (funext (branches n hn (by omega) j))
    rw [graft_eq_mul_branch, eq]
    exact sat_of_rep _ (denom _ (by omega) hp) (closed a n ha hn hp i j)
  · intro n hn hp x hx
    obtain ⟨m, mn, hx⟩ := hx
    have sub : (T n).span ≤ (balance bD D n).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact silent n hn hp i
    have e := LinearMap.mem_ker.mp (sub hx)
    rw [map_smul, smul_eq_mul, mul_eq_zero] at e
    change f (balance bD D n x) = 0
    rw [e.resolve_left mn, map_zero]

end IntegerPacket
end RKResearch.Certified.Graded.AugmentedOrder
