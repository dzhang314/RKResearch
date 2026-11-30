# The actual sharp original suffix kernel is an invariant pure space

On a literal original strict `Fin 18` tableau with ordinary
`HasOrder 12` and \(f_6=7\), form the actual raw-coordinate
subspace \(J\) supported on physical rows 13 through 18
and killed by every separate local \(h\)-pool, where
\(h=2(bY)A-bY^2\). The raw guard \(b_i=0\) applies to each
possible input coordinate. The original anchored kernel
gives \(J\subset F_6\), without any assumption on the
weight of the physical origin. Multiplication by the
original clock preserves this exact \(J\) (at one fibre
it multiplies the signed mass by that same clock).

There are two independently proved routes to \(AJ\subset J\):

- All **living** clocks are physically distinct. The paid
  ordinary \(b\)-pool already kills each living tap,
  with repeated raw clocks fully retained.
- The actual living grade-six pure image is in its living
  quintic clock spread. The
  [joint-fibre kernel](../erk12-eighteen-native-joint-fibre-kernel/README.md)
  uses both pools with the earned raw \(h\)-silence and ratio
  guards. It does not assume raw and living clocks all distinct.

On each input from \(J\), the
[literal paid advance theorem](../erk12-eighteen-native-literal-paid-pools/README.md)
supplies zero of every original \(b\)-pool and \(h\)-pool.
The appropriate guard restores raw support, and strictness
keeps the output late. This proves actual \(A,C\)-invariance
as submodule statements on the original stage coordinate space.

No quotient has yet been formed, and the result asserts
neither ordinary rooted order of a later quotient nor the
full sharp-rank or width-eighteen contradiction.

## Replay

Direct public imports: `ERK12WidthEighteenLiteralPaidPools` and
`ERK12WidthEighteenJointFibreKernel`. Load their compiled outputs
and audited pinned predecessors on LEAN_PATH.

    lean -j1 -M2200 -o ERK12WidthEighteenLiteralSuffixKernel.olean ERK12WidthEighteenLiteralSuffixKernel.lean

Verified in 12.6 seconds with pinned Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The only diagnostics
were unused simp arguments in the standalone clock-pool
diagonal identity. All four printed endpoints use just
`propext`, `Classical.choice` and `Quot.sound`.
