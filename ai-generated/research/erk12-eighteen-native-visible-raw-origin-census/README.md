# Exact visible high-zero physical census

For strict original order-twelve `Fin 18` with sextic pure
rank seven and a nonzero visible quintic image, let `z` be
the number of actual zero output weights, `r` the true
weighted quintic rank, `ell` the number of distinct active
raw h clocks, and `o` the rank of physical-origin evaluation
on the actual raw numerical grade-six bank.

The literal anchor kernel is the genuine raw pure sextic,
so rank-nullity gives its dimension difference exactly `o`.
This rank is zero or one, and it is zero if the **physical**
origin weight is nonzero. The original raw numerical rank
formula and equality of the visible raw pure sextic and
quintic give `z = 5−r+ell+o`. Together with the paid
bounds, at `z ≥ 6` the exhaustive six necessary tuples are:

```text
(z,r,ell,o)
(6,2,2,1)
(6,1,1,1)
(6,1,2,0)
(7,1,2,1)
(7,1,3,0)
(8,1,3,1)
```

The arithmetic is independent of the actual tableau proof.
Compile `ERK12WidthEighteenVisibleCensusArithmetic` first
(only stock Init), then `ERK12WidthEighteenVisibleRawOriginRank`
after public `ERK12WidthEighteenVisibleExactCore`, then
`ERK12WidthEighteenVisibleRawOriginCensus` with those two.
The scalar file checked with Lean 4.34.1, 4.35.0, exact 4.36.0
(commit 611c117b, no Mathlib path), and 4.37.0-rc1. The latter
two actual-native files checked at the project 4.36 Mathlib pin,
all standard axioms. This enumerates but does not exclude the
six visible high-zero cases.
