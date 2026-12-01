# True original common-root event budget

`actual_common_split_event_budget` proves at least `r+6` original
events counted as `|O| + |B|`, not as distinct numeric labels.
O consists of detected common heads; B consists of detected ordinary
features or true common tie failures. The original local E6/core
rank contributes zero before a common opening, at most one while
the chosen first tie still clears, and at most two after it fails.
An ordinary clock contributes at most its one feature, plus the
separate possible scalar at the numeric origin. Summing the exact
original ranks uses the actual retained cut with its earlier rows kept.

No coprime count, assumed late completion, or compressed-row order
is used. No two events occur on the same actual row by a separate
generic chronology theorem.

Direct public imports: `ERK12WidthEighteenCommonOrdinaryLocalDebit`,
`ERKNativeCommonTwoEventClock`. Lean 4.36.0 (611c117b),
Mathlib fc4f59e5, direct `-j1` check 2.755 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
