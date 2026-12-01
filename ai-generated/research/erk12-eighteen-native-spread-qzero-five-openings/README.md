# ERK12 width 18: five actual fixed mixed openings and the next paid mark

In the original sharp true late-line frame with (Q=0) and
all five genuine fixed constants observed, the literal fifth
opening yields the original measured slope frame
`SharpQZeroFiveOpenings`. The frame keeps the last free model
coordinate immediately before the fifth opening, the four
already observed constants, and at least (r+1) measured
completion/head-mark events. Relative dimension two is bound
to an actual completed model event. The next original paid
mark transition respects the exact degrees of a mixed scalar
head input, not an assumed reduced tableau order.

Compile in this order after the preceding mixed ingress:
1. `ERK12WidthEighteenSpreadQZeroCompletionAsEvent`.
2. `ERK12WidthEighteenSpreadQZeroLiteralFiveOpenings`.
3. `ERK12WidthEighteenSpreadQZeroPaidMarkStep`.

Pinned Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
passed in 1.455, 1.719 and 1.872 s wall. All printed
axiom lists are standard only. The last source has an old
redundant tactic linter notice only.
