import RKCert.ReviewedNative.ACWordComplementaryCut

open RKResearch RKResearch.Certified.Graded Reverse

#check exists_weighted_clock_reflection
#check Reverse.LastActive.dirk_primitiveBack_tail
#check Reverse.LastActive.dirk_primitiveBack_tail_of_explicit_one
#check Reverse.LastActive.dirk_reverseWordDefect_tail_of_explicit_one

#print axioms exists_weighted_clock_reflection
#print axioms Reverse.LastActive.dirk_primitiveBack_tail
#print axioms Reverse.LastActive.dirk_primitiveBack_tail_of_explicit_one
#print axioms Reverse.LastActive.dirk_reverseWordDefect_tail_of_explicit_one

section

variable {K : Type*} [Field K] {s h : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b x y : Fin s → K} {t i : Fin s}
    {a : Fin (h+1) → K}

-- The original tableau's forward polynomial goes from c to 1−c.
example (hx : x - (∑ k, a k • nodes A ^ k.val) ∈ acWordZeroSpace A h) :
    ∃ v : Fin (h+1) → K,
      x - (∑ k, v k • reflectedClock A ^ k.val) ∈ acWordZeroSpace A h := by
  obtain ⟨v, e⟩ := exists_weighted_clock_reflection (nodes A) (1 : Fin s → K) a
  refine ⟨v, ?_⟩
  rw [show (∑ k, v k • reflectedClock A ^ k.val) = ∑ k, a k • nodes A ^ k.val by
    simpa only [one_mul] using e]
  exact hx

-- The reflected reverse row goes back to c, without changing b or its defect.
example (hy : y - (∑ k, a k • reflectedStageWeight A b k.val) ∈ reverseWordDefect A b h) :
    ∃ v : Fin (h+1) → K,
      y - (∑ k, v k • directStageWeight A b k.val) ∈ reverseWordDefect A b h := by
  obtain ⟨v, e⟩ := exists_weighted_clock_reflection (reflectedClock A) b a
  refine ⟨v, ?_⟩
  rw [show (∑ k, v k • directStageWeight A b k.val) = ∑ k, a k • reflectedStageWeight A b k.val by
    rw [reflectedClock, sub_sub_cancel] at e
    exact e]
  exact hy

-- The higher reverse monomial exception is genuinely inconsistent with the
-- real terminal anchor. This is an interface test, not a rank or width claim.
example (L : LastActive b t) (ha : A.IsLowerTriangular) (diagonal : A t t = 0)
    (ct : nodes A t = 1) (ci : nodes A i = 0) (yi : y i ≠ 0)
    (stop : ∀ j, i < j → y j = 0) (lead : (∑ k, a k) ≠ 0)
    (hy : y - (∑ k, a k • directStageWeight A b k.val) ∈ reverseWordDefect A b h) :
    False := by
  have tail := L.dirk_reverseWordDefect_tail_of_explicit_one ha diagonal ct h hy
  have it : i ≤ t := by
    by_contra! e
    have z := mem_tailZero.mp tail i e.le
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, directStageWeight,
      L.after i e, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero] at z
    exact yi z
  have lt : i < t := lt_of_le_of_ne it (by
    intro e
    rw [e, ct] at ci
    exact one_ne_zero ci)
  have z := mem_tailZero.mp tail t le_rfl
  simp only [Pi.sub_apply, stop t lt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    directStageWeight, ct, one_pow, mul_one, ← Finset.sum_mul, zero_sub, neg_eq_zero] at z
  exact (mul_ne_zero lead L.live) z

end
