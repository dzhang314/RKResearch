# Exact retained-coordinate range and its strict decrease

For the generic latest-active clock projection \(\pi\), a physical
coordinate is retained if it was unselected or is the chosen latest
\(h\)-active representative of its selected clock fibre. The
projected range is **exactly** the coordinate space supported on
those retained original positions. In particular every vector on
those positions is individually fixed by \(\pi\): at each chosen
slot its only contributing retained read is its own nonzero
\(h_i\) term in the local pool.

If the kernel of \(\pi\) is nontrivial, at least one original
position is absent from the retained set. Otherwise the exact
range statement makes every kernel vector a projected image;
idempotence then forces it to vanish. Thus the retained card is
strictly smaller than the original width. No actual tableau order
on a reduced coordinate type is assumed.

## Replay

Direct public import: `ERK12LatestClockProjectionKernel`.
With compiled dependencies on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12LatestClockProjectionRange.olean ERK12LatestClockProjectionRange.lean

Verified without diagnostics in 13.640 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both public
endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
