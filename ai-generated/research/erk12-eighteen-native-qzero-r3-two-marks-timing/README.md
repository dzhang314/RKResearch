# Exact original fourth-opening and second-mark timing

Given the certified literal fifth opening with two head-only marks,
select the actual fourth model opening and the actual second
nonmodel mark by their monotone original prefix thresholds.
Record the exact model and mark sets at both literal one-step
transitions, using the original tableau row labels.

The two selected rows are different: the fourth-opening clock is
a genuine model, and the second marked clock is not a model.
Thus either the second mark has already occurred at the fourth
input, or the fourth opening has already occurred at the second
mark input. This lemma does not by itself exclude either placement.

Endpoint: actual_qzero_two_marks_relative_to_fourth.
Direct public import: ERK12WidthEighteenQZeroR3FifthOpeningPayment.
Pinned Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
direct -j1 check took 5.808 seconds and printed
[propext, Classical.choice, Quot.sound].
