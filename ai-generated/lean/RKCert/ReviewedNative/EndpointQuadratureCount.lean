module

public import RKCert.ReviewedNative.ReviewedQuadratureUnboundedCensus
import Lean.Elab.Tactic.Omega

@[expose] public section

open Polynomial
open RKCert.ReviewedNative.UnitBetaSquareMass
open scoped BigOperators Classical Matrix

namespace RKCert.ReviewedNative.FormalSignedQuadrature

/-- Exact unit moments require enough nonzero masses away from the right
endpoint. No sign condition on the masses or location of the nodes is used. -/
theorem UnitLaw.nonunit_support_budget
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {T : Finset K} {μ : K → K} {b : ℕ} (law : UnitLaw T μ b) :
    (b+1)/2 ≤ ((T.erase 1).filter fun x => μ x ≠ 0).card := by
  let A : K[X] := 1-X
  have hp : ∀ Q : K[X], Q ≠ 0 → 0 < mass (A * Q^2) := by
    intro Q hQ
    simpa [A, betaWeight] using mass_beta_square_pos 0 1 hQ
  have hd : A.natDegree ≤ 1 := by
    simpa [A] using (natDegree_sub_le (1 : K[X]) X)
  have hs : effectivePositive A T μ ⊆ (T.erase 1).filter (fun x => μ x ≠ 0) := by
    intro x hx
    obtain ⟨ht, hpos⟩ := Finset.mem_filter.mp hx
    have notone : x ≠ 1 := by
      intro e
      subst x
      simp [A] at hpos
    have nz : μ x ≠ 0 := by
      intro e
      simp [e] at hpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨notone, ht⟩, nz⟩
  have h := law.positive_localizer_budget A hp
  have hc := Finset.card_le_card hs
  omega

end RKCert.ReviewedNative.FormalSignedQuadrature

namespace RKResearch.Certified.Graded.SignedQuadrature

open RKResearch RKResearch.Certified.Graded.EffectiveDonors
open RKCert.ReviewedNative.FormalSignedQuadrature

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

/-- The same bound for the actual signed RK quadrature, grouped by numerical
abscissa. No unit site or nonzero aggregate at the unit site is required. -/
theorem order_half_le_nonunit_aggregates {p : ℕ} {A : Matrix ι ι K} {w : ι → K}
    (ho : HasOrder p A w) : p/2 ≤ ((activeAggregates (nodes A) w).erase 1).card := by
  by_cases h : p = 0
  · simp [h]
  have hp := Nat.pos_of_ne_zero h
  have raw := (unit_law ho hp).nonunit_support_budget
  rw [Nat.sub_add_cancel hp] at raw
  exact raw.trans (Finset.card_filter_le _ _)

/-- A physically weighted unit row adds one distinct individually weighted
site, even if all weights at the unit abscissa cancel in the aggregate. -/
theorem order_half_add_one_le_individually_weighted_sites
    {p : ℕ} {A : Matrix ι ι K} {w : ι → K} (ho : HasOrder p A w)
    (i : ι) (hi : nodes A i = 1) (hw : w i ≠ 0) :
    p/2+1 ≤ ((Finset.univ.filter fun j => w j ≠ 0).image (nodes A)).card := by
  let T := (Finset.univ.filter fun j => w j ≠ 0).image (nodes A)
  have hs : activeAggregates (nodes A) w ⊆ T := by
    intro x hx
    by_contra h
    apply activeAggregates_mass_ne_zero hx
    unfold clockMass
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · by_contra hnj
      exact h (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩, hj⟩)
    · rfl
  have hone : (1 : K) ∈ T := Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hi⟩
  have hcard := Finset.card_le_card (Finset.erase_subset_erase (1 : K) hs)
  have hbound := (order_half_le_nonunit_aggregates ho).trans hcard
  rw [← Finset.card_erase_add_one hone]
  exact Nat.add_le_add_right hbound 1

end RKResearch.Certified.Graded.SignedQuadrature
