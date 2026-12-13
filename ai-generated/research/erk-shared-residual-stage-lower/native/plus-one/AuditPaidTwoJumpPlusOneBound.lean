module

import RKPaidTwoJumpPlusOneBound

open RKResearch
open RKResearch.Certified.Graded.ForwardPaid

#check @order_two_mul_sub_five_le_stages_field
#check @order_two_mul_sub_five_le_stages_ring
#print axioms order_two_mul_sub_six_le_stages_ring
#print axioms order_two_mul_sub_five_le_stages_field
#print axioms order_two_mul_sub_five_le_stages_ring

section
variable {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b) : 18 ≤ s :=
  order_two_mul_sub_six_le_stages_ring strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 14 A b) : 23 ≤ s :=
  order_two_mul_sub_five_le_stages_ring strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 20 A b) : 35 ≤ s :=
  order_two_mul_sub_five_le_stages_ring strict ho (by decide)

end
