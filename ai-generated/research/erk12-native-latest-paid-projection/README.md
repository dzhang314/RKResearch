# Strict latest-clock descent of literal paid linear words

Let \(\pi\) be the preceding normalized latest-active projection on
any original physical mask, over any field. For a strict original
matrix \(A\) put \(M'=\pi A\pi\) on the original coordinate type. The
source proves strict chronology of \(M'\) from the earlier-zero
property of \(\pi\), even before assuming advance invariance.

If the **actual** \(\ker\pi\) is \(A\)-invariant, write
\(v=\pi v+(v-\pi v)\). The second summand is in the kernel; thus
\(\pi Av=M'\pi v\). Together with exact commuting of \(\pi\) with
the original clock diagonal, this transports every finite product
of the two linear operators. The exact signed \(h\)-moment on each
transported numerical vector agrees with the original one.

The word theorem takes the original input explicitly. In particular
an original constant becomes \(\pi\mathbf 1\), not a newly supplied
constant on an assumed ordinary tableau. Neither coordinatewise
products of arbitrary rooted columns nor ordinary rooted order are
asserted on the projected system. Dropping empty coordinates and
the actual tableau-specific invariance are separate modules.

## Replay

Direct public imports: `ERK12LatestClockProjectionKernel` and
`RKCert.ReviewedNative.CausalStage`. With these compiled dependencies
on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12LatestPaidProjection.olean ERK12LatestPaidProjection.lean

Verified without diagnostics in 17.856 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The four public
endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
