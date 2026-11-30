# Exact full support and common multiplier for distinct signed masses

On a set of \(n\) physical positions with distinct numerical
clocks and nonzero \(h\)-entries, a nonzero vector supported on
that set which kills the first \(n-1\) consecutive clock moments
has nonzero value at every one of those positions. Otherwise
its support has at most \(n-1\) sites and the exact finite
signed-pool detector kills all values.

If pointwise multiplication by a function also kills those same
moments, subtract the multiplier at a fixed retained coordinate
times the original vector. The difference omits that coordinate,
so the same detector makes the difference zero. The multiplier
is constant on the entire supported bank. No derivative of a
nodal hull, sign, positivity, or nonzero clock assumption is
needed. This result is field-linear and not a tableau conclusion.

## Replay

Direct public import: `ERK12ProtectedClockPools`. With pinned deps:

    lean -j1 -M2200 -o ERK12ActiveDistinctMass.olean ERK12ActiveDistinctMass.lean

Verified without diagnostics in 2.757 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All three
printed endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
