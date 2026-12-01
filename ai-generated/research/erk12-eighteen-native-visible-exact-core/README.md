# Exact visible quintic raw core and moving rank

In the original sharp, visible quintic `Fin 18` chart, the
actual raw subspace of `F5` is its exact invariant core, not
merely a subspace with the same projected rank. The original
`F6` raw kernel already agrees with `F5`'s, so clock advance
preserves it. Exact maximal invariant-core identification then
gives the equality.

Rank-nullity now identifies the genuine one-head length `r`
with the original weighted quintic rank. If `z` counts literal
zero weights and `ell` counts literal distinct active raw
quadratic-adjoint labels, the native bounds are
`1 ≤ r ≤ 4`, `z + 2 r ≤ 10`, and `ell + r ≤ 4`.
In particular six or more zeros force head length at most two,
and seven or more force length one. There is no exclusion of
these remaining cases here.

Compile `ERK12WidthEighteenVisibleExactCore.lean` after public
`ERK12WidthEighteenSharpInvariantCore` and
`ERK12WidthEighteenVisibleGhostCount`. The direct pinned Lean
4.36 check reports only standard axioms; arithmetic is field
generic in characteristic zero.
