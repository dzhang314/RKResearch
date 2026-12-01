module

public import RKCert.ReviewedNative.SDIRK8PhysicalTall7

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix ScalarWordMoments
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

set_option maxHeartbeats 2000000 in
theorem tall6 (h : HasOrder 8 A b) (g : K) :
    5040 * row b (Op.eval A (hp g 6) 1) = M g := by
  rw [row_eval_eq_scalar h _ (by simp)]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single0 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 0) 1) = (8*asix g 0)*M g + (6-2*(0:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single1 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 1) 1) = (8*asix g 1)*M g + (6-2*(1:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single2 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 2) 1) = (8*asix g 2)*M g + (6-2*(2:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single3 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 3) 1) = (8*asix g 3)*M g + (6-2*(3:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single4 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 4) 1) = (8*asix g 4)*M g + (6-2*(4:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single5 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 5) 1) = (8*asix g 5)*M g + (6-2*(5:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

set_option maxHeartbeats 2000000 in
theorem single6 (h : HasOrder 8 A b) (g : K) :
    241920 * row b (Op.eval A (single g 6) 1) = (8*asix g 6)*M g + (6-2*(6:K))*L g := by
  rw [row_eval_eq_scalar h _ (single_paid _ (by decide))]
  norm_num [scalar, terminal, hp, hop, asix, single, mark, pair, L, M, P]
  ring

end RKResearch.Certified.Graded.SDIRKEightDepth
