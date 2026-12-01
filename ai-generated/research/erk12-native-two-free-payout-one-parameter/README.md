# Two distinct fixed cardinal primitives cannot enter one line on four reads

`two_distinct_free_cardinal_payouts_not_one_parameter` invokes
the already checked exact two-column independence on four true
model labels. If two distinct cardinal primitive columns shared
one output scalar parameter times the same weight, their exact
nonzero off/diagonal entries force a usable nonzero coefficient
and a forbidden vanishing linear combination. The four labels
may include one of the two original input axes.

Direct public import: `ERK12NativeTwoFreeCardinalColumns`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.393 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
