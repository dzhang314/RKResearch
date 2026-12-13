module

import RKCert.ReviewedNative.ACWordSeparation
import RKCert.ReviewedNative.DIRKForwardRank

open Module RKResearch.Certified.Graded

#check @dirk_acWord_forward_rank

/-- At q=p=5 all source grades are paid, without any order-six assumption. -/
private theorem word_only_dirk_forward_rank_five {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (h : HasACWordOrder 5 A b) :
    3 + finrank K (acWordZeroSpace A 2) ≤ finrank K (acWordZeroSpace A 5) :=
  dirk_acWord_forward_rank ha h (q:=5) (by decide) (by decide)

#print axioms dirk_forward_lt_succ_of_paid_probe
#print axioms dirk_forward_zeroSpace_lt_succ
#print axioms word_only_dirk_forward_rank_five
