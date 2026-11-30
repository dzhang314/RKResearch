# The genuine latest-active clock projection on a finite physical mask

Fix the original coordinate type `Fin s`, a selected set of
physical rows, their numerical clocks \(c_i\), and row coefficients
\(h_i\). Within each selected clock fibre the latest position
with \(h_i\ne0\) is kept. Every other selected coordinate is
blanked, including silent rows. Rows outside the selection
are left literally unchanged.

This source constructs the actual linear projection entry;
on the kept slot \(i\) its coordinate is
\[
                 \frac{\sum_{j\ {\rm selected},\,c_j=c_i}h_jv_j}{h_i}.
\]
The denominator is a single original nonzero coefficient,
not a sum of coefficients. It allows arbitrary signs, zero
and repeated numeric clocks, and empty or silent fibres.

Every potentially nonzero pooled source \(j\) precedes or
equals its retained target \(i\), by the physical `max'`
witness. Thus if the original inputs through \(i\) are zero,
the projected value at \(i\) is zero. A mask consisting only
of \(b\)-raw rows preserves all the weighted living products
\(b_i v_i\) coordinatewise, not merely their aggregate at
the same clock. The original b-weights therefore need no
normalization.

This is a finite physical construction over any field.
It does not itself prove the exact kernel or derive any
ordinary rooted order. The later kernel and paid-word proofs
are independent.

## Replay

Direct public import: `ERK12ProtectedClockPools`. With that
compiled module and the pinned public/Mathlib caches on LEAN_PATH:

    lean -j1 -M2200 -o ERK12LatestClockProjection.olean ERK12LatestClockProjection.lean

Verified without diagnostics in 16.0 seconds on Lean 4.36.0
compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The four printed endpoints use only `propext`,
`Classical.choice` and `Quot.sound`.
