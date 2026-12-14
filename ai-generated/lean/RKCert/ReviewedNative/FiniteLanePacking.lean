module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Disjoint
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Choose

@[expose] public section

/-! # Packing on disjoint lanes with finitely many forbidden marks

No field, ordering, or tableau is used. A forbidden mark can spoil at
most one lane, including when the lane labels represent many depths. -/
namespace RKResearch.Certified.FiniteLanePacking

variable {ι Λ X : Type*} [Fintype ι] [Fintype Λ]

/-- A lane is clean if none of the forbidden clock labels lie in it. -/
def Avoids (E : Finset X) (I : Set X) : Prop :=
  ∀ x ∈ E, x ∉ I

theorem card_le_of_disjoint_lanes (clock : ι → X) (I : Λ → Set X)
    (disj : Pairwise fun a b => Disjoint (I a) (I b))
    (E : Finset X) (m : ℕ)
    (each : ∀ a, Avoids E (I a) →
      ∃ path : Fin m → ι, Function.Injective (clock ∘ path) ∧
        ∀ t, clock (path t) ∈ I a) :
    (Fintype.card Λ - E.card) * m ≤ Fintype.card ι := by
  classical
  let good : Finset Λ := Finset.univ.filter (fun a => Avoids E (I a))
  let bad : Finset Λ := Finset.univ.filter (fun a => ¬ Avoids E (I a))
  have badHit (a : bad) : ∃ x : E, (x : X) ∈ I a := by
    have h : ¬ Avoids E (I a) := (Finset.mem_filter.mp a.property).2
    by_contra nh
    exact h (fun x hx hI => nh ⟨⟨x,hx⟩,hI⟩)
  choose badMark mark_mem using badHit
  have badInj : Function.Injective badMark := by
    intro a b h
    apply Subtype.ext
    by_contra ne
    exact (Set.disjoint_left.mp (disj ne) (mark_mem a))
      (h.symm ▸ mark_mem b)
  have badLe : bad.card ≤ E.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective badMark badInj
  have count : good.card + bad.card = Fintype.card Λ := by
    simpa only [good, bad, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Λ))
        (fun a => Avoids E (I a)))
  have goodPath (a : good) : ∃ path : Fin m → ι, Function.Injective (clock ∘ path) ∧
      ∀ t, clock (path t) ∈ I a :=
    each a ((Finset.mem_filter.mp a.property).2)
  choose point pointInj point_mem using goodPath
  let f : good × Fin m → ι := fun z => point z.1 z.2
  have fInj : Function.Injective f := by
    rintro ⟨a,s⟩ ⟨b,t⟩ h
    have eq : clock (point a s) = clock (point b t) := congrArg clock h
    have ab : a = b := by
      apply Subtype.ext
      by_contra ne
      exact (Set.disjoint_left.mp (disj ne) (point_mem a s))
        (eq.symm ▸ point_mem b t)
    subst b
    exact Prod.ext rfl (pointInj a eq)
  have countGood : good.card * m ≤ Fintype.card ι := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
      Fintype.card_le_of_injective f fInj
  exact (Nat.mul_le_mul_right m (show Fintype.card Λ - E.card ≤ good.card by omega)).trans countGood

end RKResearch.Certified.FiniteLanePacking
