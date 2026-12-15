module

import RKCert.ReviewedNative.PaidWeightedWordMidpoint

open RKResearch FiniteRootedTree Module
open RKResearch.Certified.Graded RKResearch.Certified.Graded.Reverse

section Cleared

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {r : ℕ}

-- A genuinely shifted read, from the admitted word tests over the ring.
example (h : HasWeightedACWordOrder 1 r A b) {t : FiniteRootedTree}
    (ht : ACWordTree t) (pay : (t.order : ℕ)+1 ≤ r) :
    wordBetaDen R 2 t.order * reflectedProbe A b 0 1 (normTree A t) =
      wordBetaRise R 1 1 := by
  simpa only [Nat.add_zero] using h.reflected_probe ht 0 1 (by simpa only [Nat.add_zero] using pay)

end Cleared

section Midpoint

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b : ι → K} {m : ℕ} {o t : ι}

-- Size 8, shift m, without characteristic-zero or triangularity.
example (h : HasWeightedACWordOrder m 8 A b) (paid : IsUnit ((m+8).factorial : K))
    (hr : ∀ j, A o j = 0) :
    finrank K ↥((coeffEval A 4).range ⊔ acWordZeroSpace A 4) =
      5 + finrank K (acWordZeroSpace A 4) :=
  h.midpoint_rank paid (by decide) hr

-- Size 9, shift m+1: a live clock-one coordinate is an extra direction.
example (h : HasWeightedACWordOrder m 9 A b) (paid : IsUnit ((m+9).factorial : K))
    (hr : ∀ j, A o j = 0) (live : b t ≠ 0) (clock : nodes A t = 1) :
    coordinate (K := K) t ∉ (coeffEval A 4).range ⊔ acWordZeroSpace A 4 :=
  h.endpoint_out paid (by decide) hr live clock

end Midpoint

#print axioms HasWeightedACWordOrder.clock_probe
#print axioms HasWeightedACWordOrder.reflected_probe
#print axioms HasWeightedACWordOrder.midpoint_rank
#print axioms HasWeightedACWordOrder.endpoint_out

section FifthGrade

variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b : ι → K} {m : ℕ} {o t : ι}

example (h : HasWeightedACWordOrder m 10 A b) (paid : IsUnit ((m+10).factorial : K))
    (hr : ∀ j, A o j = 0) :
    finrank K ↥((coeffEval A 5).range ⊔ acWordZeroSpace A 5) =
      6 + finrank K (acWordZeroSpace A 5) :=
  h.midpoint_rank_succ 4 paid (by decide) hr

example (h : HasWeightedACWordOrder m 11 A b) (paid : IsUnit ((m+11).factorial : K))
    (hr : ∀ j, A o j = 0) (live : b t ≠ 0) (clock : nodes A t = 1) :
    coordinate (K := K) t ∉ (coeffEval A 5).range ⊔ acWordZeroSpace A 5 :=
  h.endpoint_out_succ 4 paid (by decide) hr live clock

end FifthGrade

#check @HasWeightedACWordOrder.midpoint_rank_succ
#check @HasWeightedACWordOrder.endpoint_out_succ
#print axioms HasWeightedACWordOrder.midpoint_rank_succ
#print axioms HasWeightedACWordOrder.endpoint_out_succ
