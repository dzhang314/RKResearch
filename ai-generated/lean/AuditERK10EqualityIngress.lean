module

public import RKCert.ReviewedNative.ERK10EqualityIngress
public import Mathlib.Basic.Real.Basic

@[expose] public section

open RKResearch RKResearch.Certified.Graded.ERK10

example {A : Matrix (Fin 14) (Fin 14) ℝ} {b : Fin 14 → ℝ}
    (ha : ∀ i j, i ≤ j → A i j = 0) (h : HasOrder 10 A b) :
    EqualityFrame A b :=
  equality_frame ha h

#print axioms RKResearch.Certified.Graded.ERK10.order_ten_at_least_fourteen
#print axioms RKResearch.Certified.Graded.ERK10.equality_frame
#print axioms RKResearch.Certified.Graded.ERK10.EqualityFrame.terminal_pure_zero
#print axioms RKResearch.Certified.Graded.ERK10.EqualityFrame.rows_distinct
#print axioms RKResearch.Certified.Graded.ERK10.EqualityFrame.second_defect_ne_zero
#print axioms RKResearch.Certified.Graded.ERK10.EqualityFrame.rank_three_quartic
