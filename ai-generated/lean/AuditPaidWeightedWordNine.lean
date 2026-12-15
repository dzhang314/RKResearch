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
