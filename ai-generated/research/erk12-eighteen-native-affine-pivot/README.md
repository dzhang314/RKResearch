# The actual affine backward h pivot is nonzero

For strict original width eighteen and ordinary `HasOrder 12`
at \(f_6=7\), in any genuine sharp six-slot retraction cut
whose second exterior reverse donor is \(h\)-active and whose
clock differs from that of protected seventeen, the actual
affine \(h\)-advance polynomial \(L\) on the retained slice is
nonzero. It has degree \(<2\) and the true penultimate root.

Assuming \(L=0\) makes the same actual original and slice
advance of \(h\) zero. The paired adjoint relations calibrate
the two retained original donors while using the full original
coordinate set for the final strict reverse propagation.
The two calibrated roots are nonzero and distinct; the
reverse-first nonzero original shadow, if present, would force
the third root at zero. Original \(hY\) has zero total mass,
whereas original \(bY^3\) has nonzero total mass by ordinary
order. This closes the affine-zero case, without requiring
a slope on any quadratic or cubic adjoint multiplier.

This is the scoped pivot prerequisite, not top visibility
or an exclusion of all \(f_6=7\). Ordinary order is used only
on the original tableau and no new ordinary quotient order
is asserted.

## Replay

Direct public imports: `ERK12WidthEighteenNewtonRowTransfer`
and `ERK12RawAffineZeroCalibration`. With pinned deps:

    lean -j1 -M2200 -o ERK12WidthEighteenAffineJoin.olean ERK12WidthEighteenAffineJoin.lean

Verified in 2.572 seconds on exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, lint only.
Both endpoints use only `propext`, `Classical.choice`
and `Quot.sound`.
