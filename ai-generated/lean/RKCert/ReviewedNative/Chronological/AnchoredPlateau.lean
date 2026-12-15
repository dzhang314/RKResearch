module

public import RKCert.ReviewedNative.Chronological.AnchoredWindow
import Lean.Elab.Tactic.Omega

public section

/-! # Exact prefix and split ranks on an anchored plateau

Index the graph by the shorter prefix. At gap zero this is the actual
cut; at gap one the transport has one more available coordinate. -/

namespace RKResearch.Certified.Graded.Chronological

open Module

variable {K : Type*} [Field K] {n g e : ℕ}

local notation "E" => Fin n → K

noncomputable section

/-- Dimension of the graph modulo the clock rows. -/
@[expose] def rowLevel (T : E →ₗ[K] E) (Y : Submodule K E) (e i : ℕ) : ℕ :=
  finrank K (rowGraph T e i ⊔ Y : Submodule K E) - finrank K Y

/-- Dimension of the primitive rows in the graph. -/
@[expose] def rowKappa (T : E →ₗ[K] E) (C : Submodule K E) (e i : ℕ) : ℕ :=
  finrank K (rowGraph T e i ⊓ C : Submodule K E)

/-- First part of a split: new graph rows still on the starting prefix. -/
@[expose] def rowIngress (T : E →ₗ[K] E) (e a c : ℕ) : ℕ :=
  finrank K (rowGraph T e c ⊓ rowPrefix K n a : Submodule K E) - finrank K (rowGraph T e a)

variable {x : Fin n → K} {T B : (Fin n → K) →ₗ[K] (Fin n → K)}
  {R C Y : Submodule K (Fin n → K)}

theorem rowGraph_mono : Monotone (rowGraph T e) := fun _ _ h =>
  inf_le_inf (rowPrefix_mono h) (Submodule.comap_mono (rowPrefix_mono (Nat.add_le_add_right h e)))

theorem rowLevel_mono : Monotone (rowLevel T Y e) := fun _ _ h =>
  Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_right (rowGraph_mono h) Y)) _

theorem rowLevel_zero : rowLevel T Y e 0 = 0 := by
  have z : rowPrefix K n 0 = ⊥ := eq_bot_iff.mpr fun u hu => show u = 0 from
    funext fun i => mem_rowPrefix.mp hu i (Nat.not_lt_zero _)
  rw [rowLevel, rowGraph, z, bot_inf_eq, bot_sup_eq, Nat.sub_self]

namespace AnchoredRows

variable (h : AnchoredRows g e x T B R C Y)
include h

/-- Intersection with the source prefix increases by at most the
actual prefix growth, even across changes of level. -/
theorem kappa_growth {a c : ℕ} (ac : a ≤ c) (endCut : c+e ≤ n) :
    rowKappa T C e a ≤ rowKappa T C e c ∧
    rowKappa T C e c + a ≤ rowKappa T C e a + c := by
  rw [rowKappa, rowKappa, h.rank a, h.rank c]
  have inc : rowPrefix K n (a+e) ≤ rowPrefix K n (c+e) :=
    rowPrefix_mono (Nat.add_le_add_right ac _)
  refine ⟨Submodule.finrank_mono (inf_le_inf_right R inc), ?_⟩
  have u := (rowPrefix K n (a+e)).finrank_sup_add_finrank_inf_eq R
  have v := (rowPrefix K n (c+e)).finrank_sup_add_finrank_inf_eq R
  have w := Submodule.finrank_mono (sup_le_sup_right inc R)
  rw [rowPrefix_finrank (by omega : a+e ≤ n)] at u
  rw [rowPrefix_finrank endCut] at v
  omega

private theorem height {a : ℕ} (ha : a ≤ n) :
    rowLevel T Y e a + finrank K (rowPrefix K n a ⊓ C : Submodule K E) ≤ a + g := by
  have u := Submodule.finrank_mono (sup_le_sup
    (show rowGraph T e a ≤ rowPrefix K n a from inf_le_left) h.yc)
  have v := (rowPrefix K n a).finrank_sup_add_finrank_inf_eq C
  rw [rowPrefix_finrank ha] at v
  have w := Submodule.finrank_mono (le_sup_right : Y ≤ rowGraph T e a ⊔ Y)
  have := h.loss
  unfold rowLevel
  omega

theorem level_cap {a : ℕ} (ha : a+e ≤ n) : rowLevel T Y e a + e ≤ 2*g+1 := by
  have u := h.height (show a ≤ n by omega)
  have v := h.paid a ha
  have w := Submodule.finrank_mono
    (inf_le_inf_right C (show rowGraph T e a ≤ rowPrefix K n a from inf_le_left))
  omega

private theorem clock_step (a : ℕ) (v : E) (hv : v ∈ rowGraph T e a) (hy : v ∈ Y) :
    x*v ∈ rowGraph T e a ∧ T (x*v) = x*T v - v := by
  have stable (i : ℕ) (u) (hu : u ∈ rowPrefix K n i) : x*u ∈ rowPrefix K n i :=
    mem_rowPrefix.mpr fun j hj => by rw [Pi.mul_apply, mem_rowPrefix.mp hu j hj, mul_zero]
  refine ⟨⟨stable a v hv.1, ?_⟩, h.clock _ hy⟩
  change T (x*v) ∈ rowPrefix K n (a+e)
  rw [h.clock _ hy]
  exact (rowPrefix K n (a+e)).sub_mem (stable _ _ hv.2) (rowPrefix_mono (Nat.le_add_right a e) hv.1)

theorem kappa_zero {a : ℕ} (z : rowLevel T Y e a = 0) : rowKappa T C e a = 0 := by
  have flat : rowGraph T e a ≤ Y := le_sup_left.trans
    (Submodule.eq_of_le_of_finrank_le (le_sup_right : Y ≤ rowGraph T e a ⊔ Y)
      (Nat.sub_eq_zero_iff_le.mp z)).ge
  have emp := rowFlag_plateau_le x T ⊥ ⊥ (rowGraph T e a) Y le_rfl
    (by simp) (by simp) (by simp) (by simpa using flat) (h.clock_step a)
  have l : rowGraph T e a = ⊥ := eq_bot_iff.mpr (by simpa using emp)
  rw [rowKappa, l, bot_inf_eq, finrank_bot]

/-- Keep both summands of the exact growth. The ingress plus the
dimension outside C cannot exceed the level. In particular a level
spent on ingress forces the entire ending graph into C. -/
theorem plateau {a c : ℕ} (start : 0 < a) (ac : a ≤ c) (endCut : c+e ≤ n)
    (eq : rowLevel T Y e a = rowLevel T Y e c) :
    let L := rowGraph T e
    let f := rowLevel T Y e
    let κ := rowKappa T C e
    let u := rowIngress T e a c
    let v := finrank K (L c) - finrank K (L c ⊓ rowPrefix K n a : Submodule K E)
    L c ≤ L a ⊔ Y ∧ κ c = κ a + u + v ∧ v ≤ u+e ∧
      u + max 1 (f a - g) + e ≤ g+1 ∧ u ≤ f (a - min e 1) ∧
      u + (finrank K (L c) - κ c) ≤ f a ∧ (u = f a → L c ≤ C) := by
  let P := rowPrefix K n
  let L := rowGraph T e
  let S := L c ⊓ P a
  let b := a - min e 1
  have inc : L a ≤ L c := rowGraph_mono ac
  have chain : L a ≤ S := le_inf inc inf_le_left
  have flat : L c ≤ L a ⊔ Y := by
    have low := Submodule.finrank_mono (le_sup_right : Y ≤ L a ⊔ Y)
    unfold rowLevel at eq
    exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_le
      (sup_le_sup_right inc Y) (by dsimp only [L] at low ⊢; omega)).ge
  have stable (i : ℕ) (v) (hv : v ∈ P i) : x*v ∈ P i :=
    mem_rowPrefix.mpr fun j hj => by rw [Pi.mul_apply, mem_rowPrefix.mp hv j hj, mul_zero]
  have pq : P a ≤ P (a+e) := rowPrefix_mono (Nat.le_add_right _ _)
  have coupled := rowFlag_plateau_le x T (P a) (P (a+e)) (L c) Y
    pq (stable _) (stable _) inc flat (h.clock_step c)
  -- Taking both target spaces equal to the final graph in the shared
  -- cost lemma isolates the inequality for the split itself.
  have split := rowFlag_plateau_cost T (P a) (P (a+e)) (L c) (L c) (L c)
    pq inc le_sup_right coupled
  rw [show P a ⊓ (P (a+e)).comap T = L a from rfl, inf_eq_left.mpr inc, inf_idem, inf_comm (P a) (L c)] at split
  have full : finrank K (P a) = a := rowPrefix_finrank (by omega)
  have wide : finrank K (P (a+e)) = a+e := rowPrefix_finrank (by omega)
  rw [full, wide] at split
  change finrank K (L a) + finrank K (L c) + a ≤ finrank K S + finrank K S + (a+e) at split
  have cost (Z A : Submodule K E) (yz : Y ≤ Z) (lo : L a ≤ A) (hi : A ≤ L c) :
      finrank K A + finrank K (L a ⊓ Z : Submodule K E) =
      finrank K (L a) + finrank K (A ⊓ Z : Submodule K E) := by
    have u := (L a).finrank_sup_add_finrank_inf_eq Z
    have v := A.finrank_sup_add_finrank_inf_eq Z
    rw [show A ⊔ Z = L a ⊔ Z from le_antisymm
      (sup_le (hi.trans (flat.trans (sup_le_sup_left yz _))) le_sup_right)
      (sup_le_sup_right lo Z)] at v
    omega
  have rise := cost C (L c) h.yc inc le_rfl
  have mid := cost C S h.yc chain inf_le_left
  have old := cost Y S le_rfl chain inf_le_left
  have lo := Submodule.finrank_mono chain
  have hi := Submodule.finrank_mono (inf_le_left : S ≤ L c)
  have cap := Submodule.finrank_mono (inf_le_inf_right C (inf_le_right : S ≤ P a))
  have miss := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (inf_le_left : P a ⊓ C ≤ P a)
      (fun j => h.anchor ((rowPrefix_mono start).trans (j.trans inf_le_right))))
  have pay := h.paid a (by omega)
  have edge := h.height (show a ≤ n by omega)
  have count : finrank K (S ⊓ Y : Submodule K E) ≤
      finrank K (L b ⊓ C : Submodule K E) := by
    have q := h.first b (by dsimp only [b]; omega)
    rw [show b + min e 1 = a by dsimp only [b]; omega] at q
    exact (Submodule.finrank_mono (inf_le_inf_right Y (inf_le_right : S ≤ P a))).trans q
  have bound := Submodule.finrank_mono (inf_le_left : L b ⊓ C ≤ L b)
  have before : L b ≤ L a := rowGraph_mono (Nat.sub_le _ _)
  have mono := Submodule.finrank_mono (inf_le_inf_right Y before)
  have mono' := Submodule.finrank_mono (inf_le_inf_right C before)
  have level (i) : rowLevel T Y e i + finrank K (L i ⊓ Y : Submodule K E) = finrank K (L i) := by
    have dim := (L i).finrank_sup_add_finrank_inf_eq Y
    have incY := Submodule.finrank_mono (le_sup_right : Y ≤ L i ⊔ Y)
    unfold rowLevel
    dsimp only [L] at *
    omega
  have here := level a
  have prior := level b
  have hit := Submodule.finrank_mono (inf_le_left : L c ⊓ C ≤ L c)
  refine ⟨flat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [rowKappa, rowIngress, S, b, P, L] at *
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro spent
    exact (Submodule.eq_of_le_of_finrank_le (inf_le_left : rowGraph T e c ⊓ C ≤ rowGraph T e c)
      (by omega)).ge.trans inf_le_right

end AnchoredRows
end

end RKResearch.Certified.Graded.Chronological
