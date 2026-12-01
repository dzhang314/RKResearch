# Three original uniform mask sources must be early

Let m be the last of the three actual preterminal mask sources. The
advance of its mask is in original F5 and vanishes at or before m.
Its affine exterior multiplier is nonzero: otherwise the advance is in
the true stable core, where the three original source evaluations are
injective, contradicting the source's nonzero column.

Thus every exterior head observed before m is at a root of the same
nonzero affine multiplier. The hypothesis of distinct exterior head
clocks makes this at most one physical slot. The first nonzero exterior
dormant clock before m, were there one, sees only this one other clock
and zero among its exterior predecessors. The positive single-shadow
lemma excludes it. With the separate assumption that a zero-clock
exterior dormant is physical origin, the predecessors of m are at most
two other mask sources, origin, and one exterior head. Every source
therefore has zero-based physical index from 1 to 4.

`ERK12WidthEighteenMinimumThreeMaskPlacement.lean` builds on the checked
ordered shadow pair. At pinned Lean 4.36.0 / Mathlib fc4f59e5, the -j1
check took 2.0 s and printed only `propext`, `Classical.choice`, and
`Quot.sound`. This theorem explicitly assumes the literal mask bank
and the two exterior guards; it is not by itself a tableau exclusion.
