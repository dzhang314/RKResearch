module

public import Init

@[expose] public section

namespace RKResearch.ERK12.ThreeLabelChronology

/-- Both paid local grade-five factors can be used with the original grade-one row. -/
theorem local_product_paid : 1 + (5 + 5) = 11 := by decide

theorem pair_read_paid : 3 + 8 = 11 := by decide

theorem original_primitives_paid (j : Nat) (hj : j < 5) :
    (j + 1) + 6 ≤ 11 := by omega

theorem head_pair_paid (k j : Nat) (hk : k ≤ 2) (hj : j ≤ 6) :
    (3 + k) + j ≤ 11 := by omega

theorem stationary_refund (r m e : Nat)
    (hr : r ≤ 5) (he : e ≤ 1) (hem : e ≤ m) (hm : m - e ≤ 5 - r) :
    (15 - m) - 2 - (5 - r - (m - e)) - 1 = 7 + r - e ∧
    6 + r ≤ 7 + r - e := by omega

theorem three_score_refund (r m k : Nat)
    (hr : r ≤ 5) (hk : k ≤ 2) (hkm : k ≤ m) (hm : m - k ≤ 5 - r) :
    (15 - m) - (5 - r - (m - k)) - 1 = 9 + r - k ∧
    6 + r ≤ 9 + r - k := by omega

theorem dense_prefix_uses_no_original_rows_removed
    (f loss prefixRank : Nat) (hf : f = 5) (hl : loss ≤ f)
    (hRestrict : prefixRank = f - loss) (hDense : 5 ≤ prefixRank) :
    loss = 0 := by omega

theorem first_two_literals (x u : Nat)
    (hx : x + 2 = 19 - 3) (hu : u + 1 = 19 - 3) :
    x = 14 ∧ u = 15 := by omega

theorem late_score_placement (t j k : Nat)
    (ht : 15 < t) (htj : t < j) (hjk : j < k) (hk : k ≤ 19) :
    t = 16 ∨ t = 17 := by omega

end RKResearch.ERK12.ThreeLabelChronology
