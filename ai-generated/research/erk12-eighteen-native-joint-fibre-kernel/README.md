# Literal b/h joint-pool kernel has no living coordinates

On an original sharp \(f_6=7\) strict order-twelve tableau with
the [actual no-spill premise](../erk12-eighteen-native-no-spill-fibres/README.md),
every vector killed by both signed local clock pools \(b\) and \(h\)
is supported only on the raw coordinates. The claim applies to a
literal arbitrary vector with those two tests; it does not assume
it has a low rooted grade.

If a physical product \(b_i v_i\) were nonzero, its vanishing
pooled value would force a second living coordinate at the same
clock, with nonzero product. The actual no-spill fibre theorem
forbids any third living peer and forces every raw \(h\)-read at
that doubled clock to vanish. Thus the \(b\)-sum and \(h\)-sum
are genuinely the two-coordinate expressions. Their determinant
is nonzero by the earned distinct \(h_i/b_i\) ratios, forcing the
first product to be zero, a contradiction. No raw term is
silently omitted.

Independently, if there is at most one physically living row
per numeric clock, the ordinary \(b\)-pools alone give the raw
conclusion. This alternative does not require no spill, and
allows arbitrary multiplicity among raw labels.

These are the separate conditions that turn paid pooled
vanishing into literal sharp suffix \(A\)-invariance. They do
not assert either condition unconditionally or claim a new
stage bound.

## Replay

Direct public imports: `ERK12WidthEighteenNoSpillFibres` and
`ERK12ProtectedClockPools`. With their compiled outputs and
the pinned public/Mathlib predecessors on LEAN_PATH:

    lean -j1 -M2200 -o ERK12WidthEighteenJointFibreKernel.olean ERK12WidthEighteenJointFibreKernel.lean

Verified without diagnostics in 17.8 seconds on pinned Lean
4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The three printed endpoints use only `propext`,
`Classical.choice` and `Quot.sound`.
