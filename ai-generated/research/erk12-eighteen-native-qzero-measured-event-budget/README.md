# Measured original Q=0 model completion and head-mark budget

The exact original local E6 rank sum after refund of actual core and late omissions is at least 7+r. Model sites each contribute at most one plus their genuine second read. At a nonzero nonmodel clock the scalar clears; at numeric zero it contributes at most one. Thus after the five model first/constant reads and numeric-zero allowance, r+1 independent actual detections must consist of model completions or nonmodel marks. Every nonzero measured nonmodel mark uses an independent original core fibre, so their total count is at most dim U+1 including numeric zero.

At genuine head length three, dim U=2, so at least one actual model completion is necessary. If at most two total nonmodel marks occur, at least two distinct original model fibres complete. No event timing or positive individual weights assumed, and no claimed stage bound.

Endpoints: `actual_qzero_measured_completion_and_mark_budget`, `actual_qzero_total_nonmodel_marks_le_core_add_one`. Public imports `ERK12WidthEighteenQZeroR3MarkedChronology`, `ERKNativeRankFourCompletionCapacity`, `ERK12WidthEighteenQZeroCoreForeignBound`. Exact module-style pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenQZeroMeasuredEventBudget.olean" ERK12WidthEighteenQZeroMeasuredEventBudget.lean

Direct replay 9.269 s. Only propext, Classical.choice, Quot.sound.
