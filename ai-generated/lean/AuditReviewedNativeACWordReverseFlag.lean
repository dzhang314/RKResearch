module

import RKCert.ReviewedNative.ACWordReverseFlag

open RKResearch.Certified.Graded RKResearch.Certified.Graded.Reverse

#check @adjointFlag_annih
#check @primitiveBack_acWord_annih

/-- Exact payment at p=11, q=5, n=4; no full order or triangularity. -/
private theorem word_only_reverse_cut {K : Type*} [Field K] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K} (h : HasACWordOrder 11 A b) :
    primitiveBack A b 4 ≤ annih (acWordSpace A 5) :=
  primitiveBack_acWord_annih h 5 4 (by decide)

#print axioms adjointFlag_annih_of_graded_columns
#print axioms primitiveBack_acWord_annih
#print axioms word_only_reverse_cut
