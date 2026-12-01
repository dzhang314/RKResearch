# ERK12 width 18: actual visible-quintic tail fold

Let the original strict physical 18-stage tableau have `HasOrder 12`
over a characteristic-zero field, with true pure sextic rank seven and
visible quintic ((BF_5\ne0)). For any original paid retained-tail
kernel, its column is true quintic because the raw sextic and quintic
kernels are equal. Its advance is true sextic. If there is no late
original sextic outside (F_5+CF_5) at the cut, that advance
belongs to the spread, and its separate already-paid (b,h) pools imply
that it is raw. This is exactly the real retained composable fold
criterion. The retained map transports the old pools and old labels;
no ordinary shortened-tableau order is asserted.

Direct project imports: `ERK12WidthEighteenSharpJointPoolsSingleClock`,
`ERK12WidthEighteenAllRawFold` (common retained interface),
`ERK12WidthEighteenVisibleExactCore`. Checked on pinned Lean 4.36.0
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, both printed theorems
standard-only. The explicit unused `b` in the definition of
`ActualSharpLateSpreadSpill` matches the existing original-tableau
interface; the predicate itself reads only (A) and the original cut.
