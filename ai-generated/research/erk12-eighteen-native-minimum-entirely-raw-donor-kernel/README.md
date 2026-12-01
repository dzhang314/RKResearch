# Exact original donor-read kernel at eight internal raw stages

The original internal raw coordinate space is mapped to the
actual three living A-reads, without modifying the tableau.
The first native theorem makes this map onto whenever the
precise chronological three-reader condition and entirely raw
F6 are supplied. It uses the already verified determinant and
literal masked columns, not ordinary order on a cropped chart.

At original strict width eighteen with ordinary HasOrder 12,
if there are exactly eight internal zero outputs, the kernel
of those three original reads is exactly the true pure quintic
(restricted along the internal raw subtype). The proof uses
original quintic rank five, exact dimension eight of the
original mask, and the fact that A sends F5 into entirely raw F6.
It neither asserts the existence nor excludes the equality case.

## Rebuild

Lean 4.36.0, pinned Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Direct public prerequisite
`ERK12WidthEighteenMinimumEntireRawDonorRank` at `7e3cab27`.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumEntireRawDonorKernel.olean" \
  ERK12WidthEighteenMinimumEntireRawDonorKernel.lean
```

Worker wall time 2.33 seconds; both printed theorem dependencies
are exactly `[propext, Classical.choice, Quot.sound]`.
