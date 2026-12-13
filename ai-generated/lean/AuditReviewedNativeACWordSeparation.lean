module

import RKCert.ReviewedNative.ACWordSeparation

open RKResearch RKResearch.Certified.Graded

#check @coeff_separated_acWord_zero_row

/-- An arbitrary zero row, with degree one beyond the defect grade. -/
private theorem word_only_rectangular {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {o : ι}
    (h : HasACWordOrder 6 A b) (hr : ∀ i, A o i = 0)
    (a : Fin 4 → K) (ha : coeffEval A 3 a ∈ acWordZeroSpace A 2) : a = 0 :=
  coeff_separated_acWord_zero_row (d := 3) (j := 2) h hr (by decide) (by decide) a ha

#print axioms coeff_separated_acWord_zero_row
#print axioms word_only_rectangular
