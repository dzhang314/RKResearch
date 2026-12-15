module

import RKCert.ReviewedNative.PaidWeightedWordNine

open RKResearch.Certified.Graded RKResearch.Certified.Graded.Reverse

section

variable {K : Type*} [Field K] {s m r : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {t : Fin s}

example (h : HasWeightedACWordOrder m r A b) (paid : IsUnit ((m+r).factorial : K))
    (hr : 9 ≤ r) (strict : ∀ i j, i ≤ j → A i j = 0) (last : LastActive b t) :
    12 ≤ t.val+1 :=
  h.last_position_at_least_twelve paid hr strict last

-- Positive shift: size nine pays 10!, with no full rooted-order premise.
example (h : HasWeightedACWordOrder 1 9 A b) (paid : IsUnit ((10 : ℕ).factorial : K))
    (strict : ∀ i j, i ≤ j → A i j = 0) (last : LastActive b t) (short : t.val+1 ≤ 11) :
    False :=
  (by decide : ¬12 ≤ 11) ((h.last_position_at_least_twelve paid (by decide) strict last).trans short)

end

#check @HasWeightedACWordOrder.last_position_at_least_twelve
#print axioms HasWeightedACWordOrder.last_position_at_least_twelve

section Shift

variable {ι R : Type*} [Fintype ι] [CommSemiring R]
variable {A : Matrix ι ι R} {b : ι → R}

-- Actual transpose weights and no field, division, or ordinary-order premise.
example (h : HasWeightedACWordOrder 2 6 A b) :
    HasWeightedACWordOrder 3 5 A (mat A.transpose b) := h.transpose_step

example (h : HasWeightedACWordOrder 2 7 A b) :
    HasWeightedACWordOrder 4 5 A ((mat A.transpose ^ 2) b) := h.transpose_pow (r := 5) (k := 2)

end Shift

section Physical

variable {K : Type*} [Field K] {s m : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {t : Fin s}
variable (strict : ∀ i j, i ≤ j → A i j = 0) (last : LastActive b t)

example (h : HasWeightedACWordOrder m 10 A b) (paid : IsUnit ((m+10).factorial : K)) :
    13 ≤ t.val+1 :=
  h.last_position_at_least_size_add_three paid (by decide) strict last

example (h : HasWeightedACWordOrder m 11 A b) (paid : IsUnit ((m+11).factorial : K)) :
    14 ≤ t.val+1 :=
  h.last_position_at_least_size_add_three paid (by decide) strict last

end Physical

#check @HasWeightedACWordOrder.transpose_step
#check @HasWeightedACWordOrder.transpose_pow
#check @HasWeightedACWordOrder.last_position_at_least_size_add_three
#print axioms HasWeightedACWordOrder.transpose_step
#print axioms HasWeightedACWordOrder.transpose_pow
#print axioms HasWeightedACWordOrder.last_position_at_least_size_add_three

section FifthGrade

variable {K : Type*} [Field K] {s m : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {t : Fin s}
variable (strict : ∀ i j, i ≤ j → A i j = 0) (last : LastActive b t)

example (h : HasWeightedACWordOrder m 11 A b) (paid : IsUnit ((m+11).factorial : K)) :
    15 ≤ t.val+1 :=
  h.last_position_at_least_odd_midpoint 4 paid (by decide) strict last

-- One actual tap beyond the size-eleven odd cut, with the same paid factorial.
example (h : HasWeightedACWordOrder m 12 A b) (paid : IsUnit ((m+12).factorial : K)) :
    16 ≤ t.val+1 :=
  h.last_position_at_least_size_add_of_odd_cut 4 paid (by decide) strict last

end FifthGrade

#check @HasWeightedACWordOrder.last_position_at_least_odd_midpoint
#check @HasWeightedACWordOrder.last_position_at_least_size_add_of_odd_cut
#print axioms HasWeightedACWordOrder.last_position_at_least_odd_midpoint
#print axioms HasWeightedACWordOrder.last_position_at_least_size_add_of_odd_cut

section ParityRefund

variable {K : Type*} [Field K] {s m : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} {t : Fin s}
variable (strict : ∀ i j, i ≤ j → A i j = 0) (last : LastActive b t)

-- The even lower bound adds a nonzero-seed credit without a clock premise.
example (h : HasWeightedACWordOrder m 4 A b) (paid : IsUnit ((m+4).factorial : K))
    (seed : weightedSeed A b m 0 ≠ 0) : 5 ≤ t.val+1 :=
  h.last_position_at_least_midpoint_refunds 1 0 paid (by decide) (by decide) (by decide)
    strict last (a := 1) (d := 0) (by decide) (by decide)
    (fun _ => seed) (fun h0 => (Nat.lt_irrefl 0 h0).elim)

-- The q=1 boundary spends only size three: both credits, no growth step.
example (h : HasWeightedACWordOrder 1 3 A b) (paid : IsUnit ((4 : ℕ).factorial : K))
    (seed : weightedSeed A b 1 0 ≠ 0) (clock : nodes A t = 1) : 4 ≤ t.val+1 :=
  h.last_position_at_least_midpoint_refunds 0 1 paid (by decide) (by decide) (by decide)
    strict last (a := 1) (d := 1) (by decide) (by decide) (fun _ => seed) (fun _ => clock)

end ParityRefund

#check @weightedSeed
#check @HasWeightedACWordOrder.last_position_at_least_midpoint_refunds
#print axioms weightedSeed
#print axioms HasWeightedACWordOrder.last_position_at_least_midpoint_refunds
