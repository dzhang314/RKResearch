# ERK12 width 18: localized effect of balanced original pools

Let the original strict physical 18-stage tableau have `HasOrder 12`
over a characteristic-zero field, with true pure sextic rank seven.
If an arbitrary original column has separately zero (b)- and (h)-pools
at every numerical clock, its nonzero (b_i v_i) reads occupy at most
one clock. For a column in the true sextic spread (F_5+CF_5), even
that support is impossible: the original column is raw.

Each localized weighted row kills the rank-13 (E_0). A single
remaining actual (E_6) complement pairing exists. Two different
nonzero local rows yield a nonzero combination killing that pairing
and supported on just two clocks, contradicting the actual
sharp (hP_3) bank. The paid degree-four weighted spread then removes
the possible one-clock support.

Direct project imports: `ERK12WidthEighteenSharpPoolLocalAnnihilator`,
`ERK12WidthEighteenSharpNumericalComplement`. Also imports
`Mathlib.Tactic.Ring`. Checked on pinned Lean 4.36.0
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, both theorems returning only
`propext`, `Classical.choice`, `Quot.sound`. No quotient or retained
order is used.
