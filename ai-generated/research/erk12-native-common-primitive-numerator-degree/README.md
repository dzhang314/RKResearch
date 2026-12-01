# Canonical anchoring and exact common output numerator allowance

Any anchored quintic (f) factors as (XF) with degree at most four
after removing the anchor. Its actual primitive has the factored form
(XG) with degree at most five for (G).
For the paid output head polynomial (R) of degree at most (r),
the normalized deflated output numerator is (qG-D_0R).
Writing (t=|J|), its degree plus (t) is at most (r+5).
This handles zero heads/zero output, t=5 and repeated Q roots
without a leading assumption. Actual output masks are separate.

Direct public imports: `ERK12NativeCommonNormalizedNumerator`,
`ERK12NativeCardinalDegree`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.569 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
