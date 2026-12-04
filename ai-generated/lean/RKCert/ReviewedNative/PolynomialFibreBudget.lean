module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Multiset.Filter

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial

/-- A finite set uses at most the degree of a nonzero polynomial when
each projected fibre is paid for by the corresponding root multiplicity.
The statement does not require a splitting field. -/
theorem card_le_degree_of_fibre_multiplicity
    {R α : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (S : Finset α) (f : α → R) (q : R[X])
    (bound : ∀ a, (S.filter (fun t => a = f t)).card ≤ rootMultiplicity a q) :
    S.card ≤ q.natDegree := by
  have paid : S.val.map f ≤ q.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    rw [Multiset.count_map, Polynomial.count_roots]
    simpa only [Finset.card_def, Finset.filter_val] using bound a
  calc
    S.card = (S.val.map f).card := by rw [Multiset.card_map, Finset.card_def]
    _ ≤ q.roots.card := Multiset.card_le_card paid
    _ ≤ q.natDegree := q.card_roots'

/-- Exhaustion at an attained cardinality cap. In applications the cap
comes from the root multiplicity budget, applied also after adjoining
one extra pair. -/
theorem mem_of_card_cap_attained {α : Type*} [DecidableEq α]
    {P : α → Prop} {S : Finset α} {n : ℕ}
    (inside : ∀ x ∈ S, P x) (size : n ≤ S.card)
    (cap : ∀ T : Finset α, (∀ x ∈ T, P x) → T.card ≤ n)
    {x : α} (hx : P x) : x ∈ S := by
  by_contra absent
  have over := cap (insert x S) (fun y hy => by
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hx
    · exact inside y h)
  rw [Finset.card_insert_of_notMem absent] at over
  omega

end RKResearch.Certified
