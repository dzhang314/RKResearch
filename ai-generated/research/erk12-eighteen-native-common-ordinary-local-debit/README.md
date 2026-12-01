# Original local ordinary debit does not require globally coprime Q

`actual_noncommon_local_debit_bound` bounds the true original
local noncore rank at a single given ordinary label. It spends
at most one detected actual feature, plus the separately anchored
possible scalar at numeric zero. It only guards the current
nonzero label from sharing D and Q; arbitrarily many other
common labels and all raw foreign Q-poles are allowed.
The eventual summed common-root rank budget is separate.

Direct public imports: `ERK12WidthEighteenNonzeroQLocalRead`,
`ERK12WidthEighteenQZeroRankFourCompletionCount`,
`ERKNativeTwoReadCapacity`. Lean 4.36.0 (611c117b),
Mathlib fc4f59e5, direct `-j1` check 4.421 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
