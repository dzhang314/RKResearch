module

import RKCert.ReviewedNative.ACWordReverseRank

open Module RKResearch.Certified.Graded RKResearch.Certified.Graded.Reverse

#check @dirk_acWord_reverse_rank_budget

/-- Exact order-eleven reverse count, retaining the initial rank. -/
private theorem word_only_dirk_reverse_rank_eleven {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder 11 A b) :
    finrank K (acWordSpace A 5) + 3 + finrank K (primitiveBack A b 1) ≤ s :=
  dirk_acWord_reverse_rank_budget ha h (q:=5) (n:=4) (by decide) (by decide)

#print axioms dirk_primitiveBack_lt_succ_of_exclusion
#print axioms reflected_target_ne_zero_of_quadrature
#print axioms word_only_dirk_reverse_rank_eleven
