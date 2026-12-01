module

public import RKCert.ReviewedNative.SDIRK8PhysicalWordDefs

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix ScalarWordMoments
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
set_option maxHeartbeats 2000000 in
theorem pair15 (h : HasOrder 8 A b) (g : K) :
    40320 * row b (Op.eval A (pair g 1 5) 1) = 1*P g + (-16:K)*L g := by
  rw [row_eval_eq_scalar h _ (pair_paid _ (by decide) (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P] <;> ring

end RKResearch.Certified.Graded.SDIRKEightDepth
