module
public import RKCert.ReviewedNative.Chronological.ERKTwoJump
import Lean.Elab.Tactic.Omega

open RKResearch Module
open RKResearch.Certified.Graded

section Local
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}

-- Neither [CharZero] nor a field order is available in this example.
example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b) :
    finrank K (zeroSpace A 5) + 4 ≤ finrank K (zeroSpace A 7) := by
  have h5 := zeroSpace_two_jump strict ho (j:=5) (by decide) (by decide) (by decide)
  have h6 := zeroSpace_two_jump strict ho (j:=6) (by decide) (by decide) (by decide)
  change finrank K (zeroSpace A 5) + 2 ≤ finrank K (zeroSpace A 6) at h5
  change finrank K (zeroSpace A 6) + 2 ≤ finrank K (zeroSpace A 7) at h6
  omega
end Local

section Ordinary
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 12 A b) : 18 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 13 A b) : 20 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 14 A b) : 22 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 15 A b) : 24 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 16 A b) : 26 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 17 A b) : 28 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 18 A b) : 30 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 19 A b) : 32 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)

example (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 20 A b) : 34 ≤ s :=
  order_two_mul_sub_six_le_stages strict ho (by decide)
end Ordinary

#check RKResearch.Certified.Graded.explicit_coeff_rectangular
#check RKResearch.Certified.Graded.zeroSpace_two_jump
#check RKResearch.Certified.Graded.order_two_mul_sub_six_le_stages
