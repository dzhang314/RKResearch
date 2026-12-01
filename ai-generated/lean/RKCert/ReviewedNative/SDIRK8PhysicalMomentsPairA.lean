module

public import RKCert.ReviewedNative.SDIRK8PhysicalPair15

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix ScalarWordMoments
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

set_option maxHeartbeats 2000000 in
theorem pair12 (h : HasOrder 8 A b) (g : K) :
    40320 * row b (Op.eval A (pair g 1 2) 1) = 4*P g + (8:K)*L g := by
  rw [row_eval_eq_scalar h _ (pair_paid _ (by decide) (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem pair13 (h : HasOrder 8 A b) (g : K) :
    40320 * row b (Op.eval A (pair g 1 3) 1) = 3*P g + (0:K)*L g := by
  rw [row_eval_eq_scalar h _ (pair_paid _ (by decide) (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem pair14 (h : HasOrder 8 A b) (g : K) :
    40320 * row b (Op.eval A (pair g 1 4) 1) = 2*P g + (-8:K)*L g := by
  rw [row_eval_eq_scalar h _ (pair_paid _ (by decide) (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem pair23 (h : HasOrder 8 A b) (g : K) :
    40320 * row b (Op.eval A (pair g 2 3) 1) = 6*P g + (0:K)*L g := by
  rw [row_eval_eq_scalar h _ (pair_paid _ (by decide) (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

end RKResearch.Certified.Graded.SDIRKEightDepth
