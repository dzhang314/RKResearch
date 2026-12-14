module

import RKCert.ReviewedNative.ACWordOrderFour

open RKResearch RKResearch.Certified.Graded

example {ι R : Type*} [Fintype ι] [CommSemiring R] {p : ℕ}
    {A : Matrix ι ι R} {b : ι → R} (h : HasACWordOrder p A b)
    (hp : 4 ≤ p) : HasOrder 4 A b :=
  h.hasOrder_four hp

#check @HasACWordOrder.hasQuadratureOrder
#check @HasOrder.hasQuadratureOrder
#print axioms HasACWordOrder.hasOrder_four
