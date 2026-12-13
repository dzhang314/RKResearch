module

import RKCert.ReviewedNative.ACWordMidpointMoments

open RKResearch.Certified.Graded RKResearch.Certified.Graded.Reverse

#check @coeff_separated_acWord_paid
#check @endpoint_coordinate_out_acWord_zero_row

/-- Unanchored moment separation with both exact budgets at p=11. -/
private theorem word_only_unanchored_eleven {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} (h : HasACWordOrder 11 A b)
    (a : Fin 6 → K) (ha : coeffEval A 5 a ∈ acWordZeroSpace A 5) : a = 0 :=
  coeff_separated_acWord_paid h (q:=5) (j:=5) (by decide) (by decide) a ha

/-- A live endpoint is outside just the counted sum at exact payment. -/
private theorem word_only_endpoint_eleven {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {o t : ι} (h : HasACWordOrder 11 A b)
    (hr : ∀ i, A o i = 0) (live : b t ≠ 0) (atOne : nodes A t = 1) :
    coordinate (K:=K) t ∉ (coeffEval A 5).range ⊔ acWordZeroSpace A 5 :=
  endpoint_coordinate_out_acWord_zero_row h (q:=5) (by decide) hr live atOne

#print axioms coeff_separated_of_quadrature_probes
#print axioms paid_shifted_constant_cauchy_of_units
#print axioms word_only_unanchored_eleven
#print axioms word_only_endpoint_eleven
