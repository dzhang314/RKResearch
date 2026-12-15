module

import RKCert.ReviewedNative.ACWordComplementaryCut

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.Graded.Chronological
open scoped BigOperators Matrix

-- The higher reverse grade is paid entirely in the original tableau.
example {K : Type*} [Field K] {s p h ℓ : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b x y : Fin s → K}
    (ho : HasACWordOrder p A b) (low : A.IsLowerTriangular) (less : ℓ < h)
    (pay : 2*h+ℓ+1 ≤ p) (i : Fin s) (ker : x ∈ (volterra A).ker)
    (start : ∀ j, j < i → x j = 0) (stop : ∀ j, i < j → y j = 0)
    (u : Fin (h+1) → K) (w : Fin (ℓ+1) → K)
    (hx : x - (∑ j, w j • nodes A ^ j.val) ∈ acWordZeroSpace A ℓ)
    (hy : y - (∑ k, u k • directStageWeight A b k.val) ∈ reverseWordDefect A b h)
    (ulive : u ≠ 0) (wlive : w ≠ 0) :
    A i i = 0 ∧ nodes A i = 0 ∧ y i * x i ≠ 0 ∧ (∑ k, u k) ≠ 0 ∧
      ∃ j, w j ≠ 0 ∧ ∀ k ≠ j, w k = 0 :=
  ho.mirrored_crossing_exception low less pay ker start stop hx hy ulive wlive

#check @HasACWordOrder.reflected_primitive_pair
#check @HasACWordOrder.mirrored_primitive_pair
#check @HasACWordOrder.mirrored_crossing_moments
#check @HasACWordOrder.mirrored_crossing_exception
#check @HasACWordOrder.reflected_crossing_exception
#check @HasACWordOrder.complementary_zero_sites

#print axioms HasACWordOrder.mirrored_primitive_pair
#print axioms HasACWordOrder.mirrored_crossing_moments
#print axioms HasACWordOrder.mirrored_crossing_exception
#print axioms HasACWordOrder.reflected_crossing_exception
#print axioms HasACWordOrder.complementary_zero_sites

-- Equal grades can pay the same scalar window if the opposite constant
-- coefficient is absent. The original natural exponent labels stay put.
example {K : Type*} [Field K] {h : ℕ} (w : Fin (h+1) → K) (origin : w 0 = 0) :
    Nat.card {j : Fin (h+1) // w j ≠ 0} ≤ h := by
  classical
  have cap := Fintype.card_subtype_lt (p := fun j : Fin (h+1) => w j ≠ 0)
    (x := (0 : Fin (h+1))) (fun live => live origin)
  rw [Fintype.card_fin] at cap
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_of_lt_succ cap

#check @reflected_critical_exception_of_support_card
#print axioms reflected_critical_exception_of_support_card
