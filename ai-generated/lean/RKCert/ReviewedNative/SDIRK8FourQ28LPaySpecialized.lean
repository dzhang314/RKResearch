module

public import RKCert.ReviewedNative.SDIRK8FourQ28LPayPage011

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
open QuadraticPackedRead IntegerPolyRootReplay MomentWindow TwoSiteSquare
variable {K : Type*} [Field K] [CharZero K]

theorem fPaid (g z : K) (p : Point cs g z) : PaidScores (chart cs false g z).T g (val D28F.v_root g z) (chart cs false g z).h (chart cs false g z).j (fScore g z) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · apply unit_of_prod (v:=val finv0 g z)
    change s_f0unit g z=1
    exact (h_f0unit g z p).symm.trans (one_atom g z)
  · apply sub_eq_zero.mp
    change s_f0fit g z=0
    exact (h_f0fit g z p).symm.trans (zero_atom g z)
  · apply unit_of_prod (v:=val finv1 g z)
    change s_f1unit g z=1
    exact (h_f1unit g z p).symm.trans (one_atom g z)
  · apply sub_eq_zero.mp
    change s_f1fit g z=0
    exact (h_f1fit g z p).symm.trans (zero_atom g z)

theorem bPaid (g z : K) (p : Point cs g z) : PaidScores (chart cs true g z).T g (val D28R.v_root g z) (chart cs true g z).h (chart cs true g z).j (bScore g z) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · apply unit_of_prod (v:=val binv0 g z)
    change s_b0unit g z=1
    exact (h_b0unit g z p).symm.trans (one_atom g z)
  · apply sub_eq_zero.mp
    change s_b0fit g z=0
    exact (h_b0fit g z p).symm.trans (zero_atom g z)
  · apply unit_of_prod (v:=val binv1 g z)
    change s_b1unit g z=1
    exact (h_b1unit g z p).symm.trans (one_atom g z)
  · apply sub_eq_zero.mp
    change s_b1fit g z=0
    exact (h_b1fit g z p).symm.trans (zero_atom g z)

theorem paid_rows (g z : K) (p : Point cs g z) : Calibrated (Q g z) (M g z):=by
  refine ⟨rfl,Nat.le_refl 10,Nat.le_refl 10,?_,rfl,rfl,?_,?_,?_⟩
  · intro k sm
    have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7:=by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rfl
  · intro k sm
    have hcases : k=0 ∨ k=1 ∨ k=2:=by omega
    rcases hcases with rfl|rfl|rfl
    · apply triple_eq
      · exact (h_win00 g z p).trans (neg_one_mul _)
      · exact (h_win01 g z p).trans (neg_one_mul _)
      · exact (h_win02 g z p).trans (neg_one_mul _)
    · apply triple_eq
      · exact (h_win10 g z p).trans (neg_one_mul _)
      · exact (h_win11 g z p).trans (neg_one_mul _)
      · exact (h_win12 g z p).trans (neg_one_mul _)
    · apply triple_eq
      · exact (h_win20 g z p).trans (neg_one_mul _)
      · exact (h_win21 g z p).trans (neg_one_mul _)
      · exact (h_win22 g z p).trans (neg_one_mul _)
  · intro k sm
    have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3:=by omega
    rcases hcases with rfl|rfl|rfl|rfl
    · apply triple_eq
      · exact h_mix000 g z p
      · exact h_mix010 g z p
      · exact h_mix020 g z p
    · apply triple_eq
      · exact h_mix100 g z p
      · exact h_mix110 g z p
      · exact h_mix120 g z p
    · apply triple_eq
      · exact h_mix200 g z p
      · exact h_mix210 g z p
      · exact h_mix220 g z p
    · apply triple_eq
      · exact h_mix300 g z p
      · exact h_mix310 g z p
      · exact h_mix320 g z p
  · intro k sm
    have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3:=by omega
    rcases hcases with rfl|rfl|rfl|rfl
    · apply triple_eq
      · exact h_mix001 g z p
      · exact h_mix011 g z p
      · exact h_mix021 g z p
    · apply triple_eq
      · exact h_mix101 g z p
      · exact h_mix111 g z p
      · exact h_mix121 g z p
    · apply triple_eq
      · exact h_mix201 g z p
      · exact h_mix211 g z p
      · exact h_mix221 g z p
    · apply triple_eq
      · exact h_mix301 g z p
      · exact h_mix311 g z p
      · exact h_mix321 g z p


end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart.FourQ28LPay
