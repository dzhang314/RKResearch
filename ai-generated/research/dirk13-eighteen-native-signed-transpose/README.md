# Signed physical transpose and fold assembly for real DIRK13

The [ninety normalized reverse reads](../dirk13-eighteen-native-reverse-reads/README.md)
now bind to the actual ten signed physical weights and true reflected
clocks. No nonnegative weights or scalar grouping shortcut is used.
The nonzero individual divisors come from the
[physical guard packet](../dirk13-eighteen-native-physical-guards/README.md).

* `D13WeightedReads.lean`: `physDef_target` identifies each of the
  six literal physical scalar defects with its scaled G/H formula.
  `uncorrected_scalar` places them in the exact graded probes.
  `uncorrected_laws` supplies local G, the G transpose action,
  the **affine** H transpose action, and the cubic YH action on
  the uncorrected physical weighted transpose.
* `D13WeightedFold.lean`: `weightedTranspose_read` proves the
  underlying signed weighted matrix action. The general single-column
  restoration is upper triangular in reverse indexing, restores the
  prescribed column value when its divisor is nonzero, and preserves
  each transpose read whenever its exact pairing agrees. The same
  file defines the explicit old/new folded matrix and proves its old
  and new actions, diagonal-block identifications and literal clocks
  when the decoder preserves constants.
* `D13WeightedPoly.lean`: the two cubic and one affine normalized
  polynomial targets have the verified probe-space expansions in
  physical clocks. Scaling uses the same nonzero selected scale.

This native result identifies the uncorrected signed weighted reads and
the exact correction operation. The literal pairing identities needed to
apply the correction, and the actual decoded old block, are separate.
There is no new rooted-order claim in this packet.

## Replay

With pinned Lean 4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, first make repo module
`RKCert.ReviewedNative.DIRK13HermiteLow` and the independently checked
reverse-read and root/guard dependencies available on `LEAN_PATH`.
Compile `D13WeightedFold.lean`, `D13WeightedPoly.lean`, and
`D13WeightedReads.lean` in that order using `lean -j1 -M4400 -o …`.
The last module's three printed theorems, and all four reported
weighted fold targets, use only `propext`, `Classical.choice`, and
`Quot.sound`. The weighted polynomial source is byte-reproducible
with `python3 -B generate_weighted_poly.py /tmp/D13WeightedPoly.lean`.
