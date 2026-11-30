# Actual latest raw-clock projection for a sharp width-eighteen tableau

The mask consists exactly of **original** physical rows thirteen
through eighteen whose original weight is zero. The operator uses
the actual reflected clock \(Y_i=1-c_i\) and true quadratic
adjoint seed \(h_i\). All nonzero original output weights are left
on their original coordinates. The full signed \(h\)-pool is
preserved at each original clock.

Its kernel is exactly the previously checked literal last-six
raw \(h\)-pool kernel. The support identification separately uses
the raw weight diagonal and actual chronology; a raw early axis
does not enter. With genuine `HasOrder 12`, strictness and
\(f_6=7\), this kernel is \(A\)-invariant under either
`NoLivingSpill` or `LiveClockInjective`. These guards mean,
respectively, exact equality of the living pure spread at grade
six, or distinct clocks only among the actual nonzero weights.
Neither guard is dropped.

This statement is a one-step, actual physical projection. It
asserts neither order for a new RK tableau nor a full width floor.

## Replay

Direct public imports: `ERK12LatestClockProjectionKernel` and
`ERK12WidthEighteenLiteralSuffixKernel`. With these compiled
dependencies on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12WidthEighteenSharpLatestProjection.olean ERK12WidthEighteenSharpLatestProjection.lean

Verified without diagnostics in 17.094 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The four public
endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
