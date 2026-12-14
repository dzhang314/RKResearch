module

public import RKCert.ReviewedNative.OrderDefectBezout
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

public section

namespace RKResearch

universe u
variable {R : Type u} [CommRing R]

/-- A proper sum gives a counterexample in the quotient by that very sum.
It therefore suffices to quantify over targets in the source universe. -/
theorem sup_eq_top_iff_universal_nonvanishing (J I : Ideal R) :
    J ⊔ I = ⊤ ↔ ∀ (S : Type u) [CommRing S] [Nontrivial S] (f : R →+* S),
      J.map f = ⊥ → I.map f ≠ ⊥ := by
  constructor
  · intro h S _ _ f hJ hI
    have he := congrArg (Ideal.map f) h
    rw [Ideal.map_sup, hJ, hI, sup_idem, Ideal.map_top] at he
    exact bot_ne_top he
  · intro h
    by_contra hne
    let _ : Nontrivial (R ⧸ (J ⊔ I)) := Ideal.Quotient.nontrivial_iff.mpr hne
    exact h _ (Ideal.Quotient.mk (J ⊔ I)) (Ideal.map_mk_eq_bot_of_le le_sup_left)
      (Ideal.map_mk_eq_bot_of_le le_sup_right)

variable {ι : Type*} [Fintype ι] (A : Matrix ι ι R) (b : ι → R)

/-- The ideal of normalized defects on the selected rooted trees. -/
@[expose] def orderDefectIdeal (W : Set FiniteRootedTree) : Ideal R :=
  Ideal.span (orderDefect A b '' W)

private theorem orderDefectIdeal_map_eq_bot_iff {S : Type*} [CommRing S]
    (f : R →+* S) (W : Set FiniteRootedTree) :
    (orderDefectIdeal A b W).map f = ⊥ ↔
      ∀ t ∈ W, orderDefect (A.map f) (f ∘ b) t = 0 := by
  rw [orderDefectIdeal, Ideal.map_eq_bot_iff_le_ker, Ideal.span_le]
  constructor
  · intro h t ht
    rw [← orderDefect_map]
    exact RingHom.mem_ker.mp (h ⟨t, ht, rfl⟩)
  · rintro h _ ⟨t, ht, rfl⟩
    exact RingHom.mem_ker.mpr ((orderDefect_map f A b t).trans (h t ht))

/-- Take W to be the entire next grade to detect exact order, or just a
chosen witness set. Only the specialized tableau must have order p. -/
theorem orderDefectIdeal_sup_eq_top_iff (p : ℕ) (W : Set FiniteRootedTree) :
    orderDefectIdeal A b {t | t.order ≤ p} ⊔ orderDefectIdeal A b W = ⊤ ↔
      ∀ (S : Type u) [CommRing S] [Nontrivial S] (f : R →+* S),
        HasOrder p (A.map f) (f ∘ b) →
        ∃ t ∈ W, orderDefect (A.map f) (f ∘ b) t ≠ 0 := by
  rw [sup_eq_top_iff_universal_nonvanishing]
  simp only [ne_eq, orderDefectIdeal_map_eq_bot_iff, Set.mem_ofPred_eq, HasOrder,
    orderDefect, sub_eq_zero, Classical.not_forall, exists_prop]

-- The three-witness example, conditional on its cleared defect identities.
-- No denominators need be canceled in a target ring.
example (B M P : FiniteRootedTree) (hB : 3 * orderDefect A b B = 77)
    (hM : 81 * orderDefect A b M = 175) (hP : orderDefect A b P = 55) :
    ∀ (S : Type u) [CommRing S] [Nontrivial S] (f : R →+* S),
      HasOrder 3 (A.map f) (f ∘ b) →
      ∃ t ∈ ({B, M, P} : Set FiniteRootedTree), orderDefect (A.map f) (f ∘ b) t ≠ 0 := by
  apply (orderDefectIdeal_sup_eq_top_iff A b 3 {B, M, P}).mp
  let I := orderDefectIdeal A b {B, M, P}
  have gen (t : FiniteRootedTree) (ht : t ∈ ({B, M, P} : Set FiniteRootedTree)) :
      orderDefect A b t ∈ I := Ideal.subset_span ⟨t, ht, rfl⟩
  have x := I.mul_mem_left 3 (gen B (by simp))
  have y := I.mul_mem_left 81 (gen M (by simp))
  have z := gen P (by simp)
  rw [hB] at x
  rw [hM] at y
  rw [hP] at z
  have h := I.add_mem (I.sub_mem (I.mul_mem_left (-2) x) y) (I.mul_mem_left 6 z)
  rw [show (-2 : R) * 77 - 175 + 6 * 55 = 1 by ring] at h
  exact (Ideal.eq_top_iff_one _).mpr (Submodule.mem_sup_right h)

end RKResearch
