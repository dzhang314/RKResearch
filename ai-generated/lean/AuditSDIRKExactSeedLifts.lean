module

import RKCert.ReviewedNative.SDIRKExactSeedLifts

open RKResearch RKResearch.Certified.SDIRKReusableCohorts

/-- The donor-free old method needed at the start of the paid
moving-cohort construction, at its exact square width. -/
private theorem bootstrap197 {K : Type*} [Field K] (box : Finset K)
    (wide : 592 < box.card) (paid : (Nat.factorial 197 : K) ≠ 0) :
    ∃ (A : Matrix (Fin 9801) (Fin 9801) K) (b : Fin 9801 → K),
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧ HasOrder 197 A b ∧ ¬HasOrder 198 A b :=
  exists_paidDiagonalOneOddBootstrap_on_box 98 box wide paid

#check @exists_paidHilbertDecoder
#check @not_hasOrder_succ_of_paidMomentDefect
#check @exists_paidExactReflectedFromHilbert_on_box
#check @exists_diagonalOneSeed
#check @exists_paidDiagonalOneOddBootstrap_on_box
#check @exists_paidEvenTerminalOfOdd_on_box
#check @bootstrap197
#print axioms exists_paidHilbertDecoder
#print axioms not_hasOrder_succ_of_paidMomentDefect
#print axioms exists_paidExactReflectedFromHilbert_on_box
#print axioms exists_diagonalOneSeed
#print axioms exists_paidDiagonalOneOddBootstrap_on_box
#print axioms exists_paidEvenTerminalOfOdd_on_box
#print axioms bootstrap197
