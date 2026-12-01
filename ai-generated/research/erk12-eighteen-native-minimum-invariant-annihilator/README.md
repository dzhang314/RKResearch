# Invariant pieces of the actual delayed minimum annihilator

In a length-n weighted polynomial band with at least n+1 actual
active clock labels, any row supported at a single numerical clock
is zero. This is ordinary degree counting at the omitted active
roots, not a positivity argument.

In the live aligned delayed minimum chart, the terminal-zero
slice of Ann(E6) is such a band. In any clock-invariant subspace
of Ann(E6), localization at a physical clock is legitimate.
A nonzero local row cannot have zero actual terminal value,
so it can occur only at the unit clock and evaluation at that
actual coordinate is injective. Every such subspace has rank
at most one. The localization proof itself needs only a field.

Direct public import: ERK12WidthEighteenMinimumAlignedDelayed.
Pinned replay: 2.143 s wall.

Lean 4.36.0 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, -j1. Checked theorem
axioms: propext, Classical.choice, Quot.sound.
