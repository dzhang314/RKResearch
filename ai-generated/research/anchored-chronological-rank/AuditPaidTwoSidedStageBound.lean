module

import RKPaidTwoSidedStageBound
import RKCert.ReviewedNative.Chronological.WordRankStep

open RKResearch RKResearch.Certified.Graded

#check @HasACWordOrder.forward_rank_step
#print axioms HasACWordOrder.forward_rank_step
#check @wordRankCharge_small
#print axioms wordRankCharge_small
#check @erk_two_sided_of_rank
#print axioms erk_two_sided_of_rank
#check @HasOrder.erk_two_sided_stages
#print axioms HasOrder.erk_two_sided_stages

variable {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

example (h : HasOrder 256 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 1428 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 8)

example (h : HasOrder 70 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 215 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 4)

example (h : HasOrder 30 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 63 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 28 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 58 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 20 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 38 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 19 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 36 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 18 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 33 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 17 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 31 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 16 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 28 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 15 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 26 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 14 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 23 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 13 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 21 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 12 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 18 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 2)

example (h : HasOrder 11 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 16 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 1)

example (h : HasOrder 10 A b) (ha : ∀ i j, i ≤ j → A i j = 0) : 14 ≤ s :=
  le_trans (by decide) (h.erk_two_sided_stages ha (by decide) 1)
