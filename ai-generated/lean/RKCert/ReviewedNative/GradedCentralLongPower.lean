module

public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open Words
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {N : Matrix I I K} {b : I→K}
variable (D : Profile N b 8)

/-- The central factor is the actual entire two-step entry, not the
contribution of a path picked in advance. The forward and reverse
outer strict powers may be contracted before this pair is inspected. -/
theorem central_window {j k : I} (z : D.Alone 3 j) (q : D.Alone 5 k) {w x : I→K}
    (back : D.Row 5 w) (front : D.Col 3 x) :
    w ⬝ᵥ fw N 2 x = w k*((N^2) k j*x j) :=
  D.two_cut (n:=2) rfl z q back front

theorem central_long_front {j k : I} (z : D.Alone 3 j) (q : D.Alone 5 k) (x : I→K)
    (front : D.Col 3 x) :
    b ⬝ᵥ fw N 5 x = (bw N 3 b) k*((N^2) k j*x j) := by
  rw [pop N b x (m:=3) (n:=2) (t:=5) rfl]
  exact D.central_window z q (D.row_power (c:=5) D.true_row) front

theorem central_long_rear {j k : I} (z : D.Alone 3 j) (q : D.Alone 5 k) (w : I→K)
    (back : D.Row 5 w) :
    w ⬝ᵥ fw N 5 1 = w k*((N^2) k j*(fw N 3 1) j) := by
  rw [←show fw N 2 (fw N 3 (1:I→K))=fw N 5 1 from fw_fw N 2 3 1]
  exact D.central_window z q back (D.col_power (D.all_col 1) 3)

theorem central_long_full {j k : I} (z : D.Alone 3 j) (q : D.Alone 5 k) :
    b ⬝ᵥ fw N 8 1 = (bw N 3 b) k*((N^2) k j*(fw N 3 1) j) := by
  rw [pop N b 1 (m:=3) (n:=5) (t:=8) rfl]
  exact D.central_long_rear z q _ (D.row_power (c:=5) D.true_row)

end RKResearch.Certified.GradedPathHeight.Profile
